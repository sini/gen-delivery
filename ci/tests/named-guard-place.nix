# THE PLACE OF A NAMED GUARD'S CONTENT BESIDE AN ASPECT MODULE. Where a guard is an aspect's only definition and a module
# mentions the same class key, the content law folds that key, and the fired value then has the import depth of every
# other part. Wrapped once more it was read before parts that were written after it. A class key no module mentions is not
# folded, and is still placed. Each row holds what a host reads and what nixpkgs reads with the guard written as its body.
{
  genDelivery,
  aspects,
  genMerge,
  nixpkgs,
  ...
}:
let
  inherit (nixpkgs) lib;
  inherit (lib) mkIf;
  inherit (aspects) guard pred;
  src = "entity:${builtins.hashString "sha256" "box"}";
  mark = n: { nixos.marks = [ n ]; };
  marksOf =
    modules:
    builtins.concatStringsSep " "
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
      }).config.marks;
  inGen =
    aspectModules: as:
    let
      cnf = {
        inherit aspectModules;
        nodeKinds = [ "host" ];
        keySemantics = {
          nixos.category = "class";
          home.category = "class";
        };
      };
      values =
        (genMerge.evalModuleTree { } [
          ((aspects.mkAspectSchema cnf).mkAspectModule { })
          { aspects = as; }
        ]).config;
      p = genDelivery.project {
        order = "preorder";
        instances =
          aspects.instancesFor cnf values.aspects
            {
              suppliers.${src}.host = "box";
              containment = { };
            }
            {
              box = {
                sources.host = src;
                members = [ "main" ];
              };
            };
        selectNodes = _: { box.aspects = [ "main" ]; };
      } cnf values;
    in
    class: marksOf (p.nodes.box.classes.${class} or [ ]);
  inNixpkgs =
    aspectModules: as:
    let
      t = lib.types;
      class = lib.mkOption {
        type = t.nullOr t.deferredModule;
        default = null;
      };
      aspect = t.submodule {
        imports = aspectModules;
        options = {
          nixos = class;
          home = class;
          includes = lib.mkOption {
            type = t.listOf (t.either t.str aspect);
            default = [ ];
          };
        };
      };
      all =
        (lib.evalModules {
          modules = [
            { options.aspects = lib.mkOption { type = t.lazyAttrsOf aspect; }; }
            { aspects = as; }
          ];
        }).config.aspects;
      walk =
        x:
        let
          v = if builtins.isString x then all.${x} else x;
        in
        [ v ] ++ builtins.concatMap walk v.includes;
    in
    class: marksOf (builtins.filter (m: m != null) (map (v: v.${class}) (walk "main")));
  # `program` is given how the guard `n` is written, and the option library of the reader
  readClass =
    class: modules: program:
    let
      all = w: { ed = mark "p"; } // program w;
    in
    {
      gen = inGen (modules genMerge) (all (guard (pred.has "host"))) class;
      nixpkgs = inNixpkgs (modules lib) (all (body: body)) class;
    };
  read = readClass "nixos";
  both = s: {
    gen = s;
    nixpkgs = s;
  };
  first = w: {
    main.includes = [
      "n"
      "ed"
    ];
    n = w (mark "u");
  };
  # writes nothing here, but mentions the class
  silent = _: [ { nixos = mkIf false { marks = [ "z" ]; }; } ];
  writes = _: [
    ({ name, ... }: { nixos = mkIf (name == "n") { marks = [ "m" ]; }; })
  ];
in
{
  flake.tests.named-guard-place = {
    # RED before: `u p`, `u m p`, `u p i`
    test-a-lone-guard-stands-where-its-aspect-is-listed = {
      expr = {
        silent = read silent first;
        writes = read writes first;
        withParts = read silent (
          w:
          first w
          // {
            n = w (mark "u" // { includes = [ (mark "i") ]; });
          }
        );
        # CONTROLS, right before: no module, and a guard beside a plain definition
        noModule = read (_: [ ]) first;
        listedLast = read silent (
          w:
          first w
          // {
            main.includes = [
              "ed"
              "n"
            ];
          }
        );
      };
      expected = {
        silent = both "p u";
        writes = both "p u m";
        withParts = both "p i u";
        noModule = both "p u";
        listedLast = both "u p";
      };
    };
    # `home` is in the same guard, and only `nixos` is mentioned
    test-a-class-no-module-mentions-is-still-placed = {
      expr =
        let
          listed =
            includes:
            readClass "home" silent (w: {
              main = { inherit includes; };
              n = w (mark "u" // { home.marks = [ "u" ]; });
              ed = mark "p" // {
                home.marks = [ "p" ];
              };
            });
        in
        {
          first = listed [
            "n"
            "ed"
          ];
          last = listed [
            "ed"
            "n"
          ];
        };
      expected = {
        first = both "p u";
        last = both "u p";
      };
    };
    # RED before by its place: `u r-own,ap p`. The module's option is read through its `apply` once.
    test-an-options-apply-runs-once = {
      expr =
        read
          (O: [
            {
              options.foo = O.mkOption {
                type = O.types.listOf O.types.str;
                default = [ ];
                apply = x: x ++ [ "ap" ];
              };
            }
            (
              { config, name, ... }:
              {
                nixos = mkIf (name == "n") { marks = [ "r-${builtins.concatStringsSep "," config.foo}" ]; };
              }
            )
          ])
          (
            w:
            first w
            // {
              n = w (mark "u" // { foo = [ "own" ]; });
            }
          );
      expected = both "p u r-own,ap";
    };
  };
}
