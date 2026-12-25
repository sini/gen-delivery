# AN EDITED COPY OF AN ASPECT IS CONTENT OF ITS OWN. `config.aspects.r // { .. }` in a list names `r` as long as it says what `r` says; edited, it is
# delivered as written there, as in nixpkgs. Contents are compared, never their order. `h1` has the user `ann`, `h0` has none. Every row holds what
# Gen gives and what nixpkgs gives, with each function written as what it gives at that host.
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
    files:
    let
      cnf = {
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
    lib.genAttrs hosts (h: answer (marksOf (p.nodes.${h}.classes.nixos or [ ])));
  hosts = [
    "h0"
    "h1"
  ];
  inNixpkgs =
    files:
    let
      t = lib.types;
      aspect = t.submodule {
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
  # `program { h; u; }`: how a function of the host and one of the user (a list of elements) are written
  read =
    program:
    let
      plain = [
        (def "r" (mark "r"))
        (def "s" (mark "s"))
        (def "b" (mark "b" // { includes = [ "r" ]; }))
      ];
      np =
        users:
        inNixpkgs (
          plain
          ++ program {
            h = body: body;
            u = body: lib.optional users body;
          }
        );
    in
    {
      gen = inGen (
        plain
        ++ program {
          h = guard (pred.has "host");
          u = body: [ (guard (pred.has "user") body) ];
        }
      );
      nixpkgs = {
        h0 = np false;
        h1 = np true;
      };
    };
  both = h0: h1: {
    gen = { inherit h0 h1; };
    nixpkgs = { inherit h0 h1; };
  };
  same = s: both s s;
  edit = mark "e";
  list = xs: (given (a: { main.includes = xs a; }));
in
{
  flake.tests.an-edited-copy-is-content-of-its-own = {
    # RED where a copy is a reference whatever it says: the edit is lost without a word.
    test-the-edit-is-delivered = {
      expr = {
        class = read (_: [ (list (a: [ (a.b // edit) ])) ]);
        listed = read (_: [ (list (a: [ (a.b // { includes = [ "s" (mark "in") ]; }) ])) ]);
        listDropped = read (_: [ (list (a: [ (a.b // { includes = [ ]; }) ])) ]);
        besideTheAspect = read (_: [ (list (a: [ "b" (a.b // edit) ])) ]);
        two = read (_: [ (list (a: [ (a.r // edit) (a.r // mark "f") ])) ]);
        inAFunction = read ({ h, ... }: [ (given (a: { main = h { includes = [ (a.b // edit) ]; }; })) ]);
        # `r` is listed too, so dropping it from the copy changes nothing here
        besideAUsersFunction = read (
          { h, u, ... }: [ (given (a: { main = h { includes = u (mark "u") ++ [ "r" (a.b // { includes = [ ]; }) ]; }; })) ]
        );
        besideATaking = read (_: [
          (def "main" (mark "m"))
          (given (a: { main = a.s; }))
          (list (a: [ (a.b // edit) ]))
        ]);
      };
      expected = {
        class = same "e r";
        listed = same "b in s";
        listDropped = same "b";
        besideTheAspect = same "b e r r" // { gen = { h0 = "b e r"; h1 = "b e r"; }; };
        two = same "e f";
        inAFunction = same "e r";
        besideAUsersFunction = both "b r" "b r u";
        besideATaking = same "e m r s";
      };
    };
    # A priority on the whole class value ranks inside the element that has it, a copy or a function's result, never against another aspect (ADR-0029).
    # RED where it reaches the reader: `f` alone, and the default is gone.
    test-a-priority-on-the-whole-class-ranks-inside-the-element =
      let
        beside = element: read ({ h, ... }: [ (given (a: { main = mark "o" // { includes = [ (element h a) "s" ]; }; })) ]);
        inAFunction = element: read ({ h, ... }: [ (given (a: { main = h (mark "o" // { includes = [ (element h a) "s" ]; }); })) ]);
        forced = lib.mkForce { marks = [ "f" ]; };
        weak = lib.mkDefault { marks = [ "d" ]; };
      in
      {
        expr = {
          forcedCopy = beside (_: a: a.r // { nixos = forced; });
          weakCopy = beside (_: a: a.r // { nixos = weak; });
          forcedCopyInAFunction = inAFunction (_: a: a.r // { nixos = forced; });
          forcedFunction = inAFunction (h: _: h { nixos = forced; });
          weakFunction = inAFunction (h: _: h { nixos = weak; });
          forcedElement = inAFunction (_: _: { nixos = forced; });
          # CONTROL: one on an option inside the value ranks at the reader, as anywhere
          inside = beside (_: a: a.r // { nixos.marks = lib.mkForce [ "f" ]; });
        };
        expected = {
          forcedCopy = same "f o s";
          weakCopy = same "d o s";
          forcedCopyInAFunction = same "f o s";
          forcedFunction = same "f o s";
          weakFunction = same "d o s";
          forcedElement = same "f o s";
          inside = same "f";
        };
      };
    # CONTROL: one that says what the aspect says is the aspect, delivered once beside it
    test-control-an-unedited-copy-is-the-aspect = {
      expr = (read (_: [ (list (a: [ "b" a.b (a.b // { description = "d"; }) (a.b // { inherit (a.b) nixos; }) ])) ])).gen;
      expected = {
        h0 = "b r";
        h1 = "b r";
      };
    };
    # A function the edit brings into a plain list is no declaration. It is refused by name where it would say something, and nobody is refused for
    # it elsewhere. RED: `h0` refused.
    test-a-function-the-edit-brings = {
      expr =
        let
          bring = f: (read ({ u, ... }: [ (list (a: [ (a.r // { includes = f u; }) ])) ])).gen;
        in
        {
          ofAUser = bring (u: u (mark "u"));
          # its condition holds for nobody here
          forAnother = bring (_: [ (guard (pred.eq [ "host" ] "another") (mark "x")) ]);
        };
      expected = {
        ofAUser = {
          h0 = "r";
          h1 = "refused";
        };
        forAnother = {
          h0 = "r";
          h1 = "r";
        };
      };
    };
  };
}
