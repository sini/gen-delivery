# WHAT AN ASPECT MODULE DEFINES REACHES WHAT IS GIVEN BY VALUE. nixpkgs runs the modules for every element of a list and for an aspect that is taken
# over. Every element here has a tag and the module writes `m-<tag>`, so a missing one shows by name. Contents are compared, never their order.
{
  genDelivery,
  aspects,
  genMerge,
  nixpkgs,
  ...
}:
let
  inherit (nixpkgs) lib;
  inherit (aspects) guard pred;
  src = kind: n: "${kind}:${builtins.hashString "sha256" "${kind}/${n}"}";
  mark = n: { nixos.marks = [ n ]; };
  marksOf =
    modules:
    builtins.concatStringsSep " " (
      builtins.sort builtins.lessThan
        (lib.evalModules {
          modules = [
            {
              options.marks = lib.mkOption {
                type = lib.types.listOf lib.types.str;
                default = [ ];
              };
            }
          ]
          ++ modules;
        }).config.marks
    );
  answer =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "refused";
  inGen =
    aspectModules: files:
    let
      cnf = {
        inherit aspectModules;
        nodeKinds = [
          "host"
          "user"
        ];
        keySemantics.nixos.category = "class";
      };
      values =
        (genMerge.evalModuleTree { } ([ ((aspects.mkAspectSchema cnf).mkAspectModule { }) ] ++ files)).config;
      entity = parent: key: identity: {
        inherit parent key identity;
        marked = false;
        bindings = { };
      };
      p = genDelivery.project {
        selectNodes = _: lib.genAttrs hosts (_: { aspects = [ "main" ]; });
        instances =
          aspects.instancesFor cnf values.aspects
            {
              suppliers = lib.listToAttrs (map (h: lib.nameValuePair (src "host" h) { host = h; }) hosts) // {
                ${src "user" "ann"}.user = "ann";
              };
              containment = lib.genAttrs hosts (h: entity null "host" (src "host" h)) // {
                ann = entity "h1" "user" (src "user" "ann");
              };
            }
            (
              lib.genAttrs hosts (h: {
                members = [ "main" ];
                sources.host = src "host" h;
              })
            );
      } cnf values;
    in
    lib.genAttrs hosts (h: {
      marks = answer (marksOf (p.nodes.${h}.classes.nixos or [ ]));
      ids = p.nodes.${h}.elementIds.nixos or [ ];
    });
  hosts = [
    "h0"
    "h1"
  ];
  inNixpkgs =
    aspectModules: files:
    let
      t = lib.types;
      aspect = t.submodule {
        imports = aspectModules;
        freeformType = t.lazyAttrsOf t.raw;
        options = {
          nixos = lib.mkOption {
            type = t.nullOr t.deferredModule;
            default = null;
          };
          includes = lib.mkOption {
            type = t.listOf (t.either t.str aspect);
            default = [ ];
          };
        };
      };
      all =
        (lib.evalModules {
          modules = [ { options.aspects = lib.mkOption { type = t.lazyAttrsOf aspect; }; } ] ++ files;
        }).config.aspects;
      walk =
        x:
        let
          v = if builtins.isString x then all.${x} else x;
        in
        [ v ] ++ builtins.concatMap walk v.includes;
    in
    marksOf (builtins.filter (m: m != null) (map (v: v.nixos) (walk "main")));
  def = name: value: { aspects.${name} = value; };
  given = f: ({ config, ... }: { aspects = f config.aspects; });
  writes = [
    (
      { name, config, ... }:
      {
        options.tag = lib.mkOption {
          type = lib.types.str;
          default = "";
        };
        config.nixos = lib.mkIf (lib.hasPrefix "[" name && config.tag != "") { marks = [ "m-${config.tag}" ]; };
      }
    )
  ];
  # one that writes nothing at all
  silent = [ { nixos = lib.mkIf false { marks = [ "m" ]; }; } ];
  intoDev = [ ({ name, ... }: { nixos = lib.mkIf (name == "dev") { marks = [ "m-dev" ]; }; }) ];
  addsToDev = [ ({ name, ... }: { includes = lib.mkIf (name == "dev") [ "r" ]; }) ];
  tagged = n: mark n // { tag = n; };
  hasHost = guard (pred.has "host");
  read =
    modules: program:
    let
      r = [ (def "r" (mark "r")) ];
    in
    {
      gen = lib.mapAttrs (_: x: x.marks) (inGen modules (r ++ program hasHost));
      nixpkgs = inNixpkgs modules (r ++ program (body: body));
    };
  both = s: {
    gen = {
      h0 = s;
      h1 = s;
    };
    nixpkgs = s;
  };
  byValue = h: x: [
    (def "x" x)
    (given (a: { main = h { includes = [ a.x ]; }; }))
  ];
  taken = h: dev: [
    (def "dev" (h dev))
    (def "main" (mark "w"))
    (given (a: { main = a.dev; }))
  ];
in
{
  flake.tests.a-module-writes-into-what-is-given-by-value = {
    # An aspect given by value in a function's list is an element of its own, beside the aspect. RED before: no `m-x`.
    test-an-aspect-listed-by-value = {
      expr = read writes (h: byValue h (tagged "x"));
      expected = both "m-x x";
    };
    # CONTROL: where no module writes, it stays the aspect, told by its id
    test-control-without-a-write-it-is-the-aspect = {
      expr = (inGen silent (byValue hasHost (mark "x"))).h1;
      expected = {
        marks = "x";
        ids = [ "x" ];
      };
    };
    # A function in a plain aspect's list is an aspect too, with all that is written in its result. RED before: no `m-` at all.
    test-a-function-in-a-plain-list = {
      expr = read writes (h: [
        (def "main" { includes = [ (h (tagged "f" // { includes = [ (tagged "in") ]; })) ]; })
      ]);
      expected = both "f in m-f m-in";
    };
    # What a module writes into a function under its own name goes with it where it is taken over. RED before: no `m-dev`, no `r`.
    test-a-function-that-was-taken-over = {
      expr = {
        writes = read intoDev (h: taken h (mark "dev"));
        lists = read addsToDev (h: taken h (mark "dev"));
      };
      expected = {
        writes = both "dev m-dev w";
        lists = both "dev r w";
      };
    };
    # What the function has not written is no definition of its taker. RED where it comes as `null`: refused. In nixpkgs the class nobody wrote is that
    # `null`, and conflicts with the taker's; Gen has always answered.
    test-a-taken-function-brings-only-what-it-wrote = {
      expr = (read silent (h: taken h { includes = [ "r" ]; })).gen;
      expected = (both "r w").gen;
    };
  };
}
