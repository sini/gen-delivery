# WHAT AN ASPECT MODULE DEFINES REACHES EVERY ELEMENT OF A FUNCTION'S LIST: one that is a function, one written as plain content, and a
# finished aspect such a function gives. Each is an aspect of its own in nixpkgs, and the modules are asked for it. Each row holds what
# ann reads, and what nixpkgs reads with every guard written as its body. RED before: the module's `m` is missing without a word.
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
  # the contents alone: no order is promised
  sorted = xs: builtins.concatStringsSep " " (builtins.sort builtins.lessThan xs);
  marksOf =
    modules:
    sorted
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
      p = genDelivery.project {
        order = "preorder";
        selectNodes = _: { ann.aspects = [ "main" ]; };
        instances =
          aspects.instancesFor cnf values.aspects
            {
              suppliers.${src "host" "h1"}.host = "h1";
              suppliers.${src "user" "ann"}.user = "ann";
              containment = { };
            }
            {
              ann = {
                members = [ "main" ];
                sources = {
                  host = src "host" "h1";
                  user = src "user" "ann";
                };
              };
            };
      } cnf values;
    in
    marksOf p.nodes.ann.classes.nixos;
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
  # `program`: given how a function of the host and one of the user is written, a list of files
  readWith = modules: program: {
    gen = inGen modules (plain ++ program (guard (pred.has "host")) (guard (pred.has "user")));
    nixpkgs = inNixpkgs modules (plain ++ program (body: body) (body: body));
  };
  read = readWith [ ];
  plain = [
    {
      aspects.a = mark "a";
      aspects.b = mark "b";
      aspects.r = mark "r";
    }
  ];
  both = s: rec {
    gen = sorted (lib.splitString " " s);
    nixpkgs = gen;
  };
  def = name: value: { aspects.${name} = value; };
  # into every element without a name of an aspect's, and into the part `q`
  writes = [
    (
      { name, ... }:
      {
        nixos = lib.mkIf (builtins.match "\\[.*|q" name != null) { marks = [ "m" ]; };
      }
    )
  ];
  silent = [ { nixos = lib.mkIf false { marks = [ "m" ]; }; } ];
  list = xs: h: _: [
    (def "main" (h (mark "o" // { includes = xs; })))
  ];
  gives = givesAfter "a";
  givesAfter = first: h: u: [
    (
      { config, ... }:
      def "main" (
        h (
          mark "o"
          // {
            includes = [
              first
              (u config.aspects.r)
              "b"
            ];
          }
        )
      )
    )
  ];
in
{
  flake.tests.a-module-writes-into-every-element = {
    test-a-plain-element-is-an-aspect-too = {
      expr = {
        between = readWith writes (list [
          "a"
          (mark "u")
          "b"
        ]);
        nested = readWith writes (list [
          "a"
          (
            mark "u"
            // {
              includes = [
                (mark "n")
                "r"
              ];
            }
          )
          "b"
        ]);
        # the list is taken over: the content goes down with its element
        taken = readWith writes (
          h: _: [
            (def "other" (
              h (
                mark "o"
                // {
                  includes = [
                    (mark "u")
                    "b"
                  ];
                }
              )
            ))
            (def "main" (h (mark "p")))
            ({ config, ... }: def "main" config.aspects.other)
          ]
        );
        silent = readWith silent (list [
          "a"
          (mark "u")
          "b"
        ]);
      };
      expected = {
        between = both "b u m a o";
        nested = both "b r n m u m a o";
        taken = {
          gen = "b m o p u";
          # the module runs once more where the taken element is merged again
          nixpkgs = "b m m o p u";
        };
        silent = both "b u a o";
      };
    };
    test-a-finished-aspect-a-part-gives-is-another-element = {
      expr = {
        writes = readWith writes gives;
        silent = readWith silent gives;
        # beside the same aspect by name it is given twice, with a module or without one
        silentBeside = readWith silent (givesAfter "r");
        noModule = read (givesAfter "r");
      };
      expected = {
        writes = both "r b m a o";
        silent = both "r b a o";
        silentBeside = both "r b r o";
        noModule = both "r b r o";
      };
    };
  };
}
