# A FUNCTION INSIDE WHAT A FUNCTION GIVES LIES WHERE ITS LIST LIES. It is an instance of its own, and the depth rule reaches it all the
# same: a list taken over by value goes down with everything written in it, and an element such a function gives by value lies
# deeper than one it names. Each row holds what ann reads, and what nixpkgs reads with every guard written as its body.
# RED on the binding of users alone, which has every such list in the order of the names.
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
  both = s: {
    gen = s;
    nixpkgs = s;
  };
  def = name: value: { aspects.${name} = value; };
  # `other` holds a function of the user between two names; `more`: what else that function gives
  other =
    more: h: u:
    def "other" (
      h (
        mark "o"
        // {
          includes = [
            "a"
            (u (mark "i" // more))
            "b"
          ];
        }
      )
    );
  taken = [
    (def "main" (mark "p"))
    ({ config, ... }: def "main" config.aspects.other)
  ];
  onNobody = [ ({ name, ... }: { nixos = lib.mkIf (name == "nobody") { marks = [ "m" ]; }; }) ];
in
{
  flake.tests.a-part-lies-where-its-list-lies = {
    test-a-part-goes-down-with-a-taken-list = {
      expr = {
        unnamed = read (h: u: [ (other { } h u) ] ++ taken);
        named = read (h: u: [ (other { name = "q"; } h u) ] ++ taken);
        twice = read (
          h: u: [
            (other { } h u)
            (def "mid" (mark "n"))
            ({ config, ... }: def "mid" config.aspects.other)
            (def "main" (mark "p"))
            ({ config, ... }: def "main" config.aspects.mid)
          ]
        );
        # beside a module that mentions the class the part is fired where it stands, and placed there
        namedBesideAModule = readWith onNobody (h: u: [ (other { name = "q"; } h u) ] ++ taken);
        # not taken: nothing moves
        untaken = read (
          h: u: [
            (other { } h u)
            (def "main" { includes = [ "other" ]; })
          ]
        );
      };
      expected = {
        unnamed = both "i o b a p";
        named = both "i o b a p";
        twice = both "i o n b a p";
        namedBesideAModule = both "i o b a p";
        untaken = both "b i a o";
      };
    };
    # A result with a `name` of its own, in an aspect a module writes into: the module's fold has given it its depth already.
    test-a-named-result-beside-a-module-stands-where-its-function-stands = {
      expr =
        readWith
          [
            (
              { name, ... }:
              {
                nixos = lib.mkIf (name == "x") { marks = [ "m" ]; };
              }
            )
          ]
          (
            h: _: [
              (def "main" {
                includes = [
                  "a"
                  "x"
                  "b"
                ];
              })
              (def "x" (h (mark "o" // { name = "own"; })))
            ]
          );
      expected = both "b o m a";
    };
    test-what-a-part-gives-by-value-lies-deeper = {
      expr = {
        listed = read (
          h: u: [
            ({ config, ... }: other { includes = [ config.aspects.r ]; } h u)
            (def "main" { includes = [ "other" ]; })
          ]
        );
        listedByName = read (
          h: u: [
            (other { includes = [ "r" ]; } h u)
            (def "main" { includes = [ "other" ]; })
          ]
        );
        guarded = read (
          h: u: [
            (def "g" (h (mark "g")))
            (
              { config, ... }:
              def "main" (
                h {
                  includes = [
                    "a"
                    (u (mark "i" // { includes = [ config.aspects.g ]; }))
                    "b"
                  ];
                }
              )
            )
          ]
        );
      };
      expected = {
        listed = both "r b i a o";
        listedByName = both "b r i a o";
        guarded = both "g b i a";
      };
    };
    # A function whose whole result is another aspect, by value: nixpkgs merges that aspect once more there, whether it is a function itself
    # or a finished one, and through as many functions as it came.
    test-a-result-given-by-value-lies-deeper =
      let
        pair =
          given: more: h: u:
          [
            (def "f" (h (mark "f")))
            (
              { config, ... }:
              def "main" (
                h {
                  includes = [
                    config.aspects.a
                    (u (given config.aspects))
                  ];
                }
              )
            )
          ]
          ++ more h;
      in
      {
        expr = {
          aFunction = read (pair (x: x.f) (_: [ ]));
          throughTwo = read (pair (x: x.k) (h: [ ({ config, ... }: def "k" (h config.aspects.f)) ]));
          finishedThroughTwo = read (h: u: [
            ({ config, ... }: def "k" (h config.aspects.r))
            (
              { config, ... }:
              def "main" (
                h {
                  includes = [
                    (u config.aspects.k)
                    config.aspects.a
                  ];
                }
              )
            )
          ]);
          # with what it lists itself: by name `b` stays where names lie
          andItsList = read (
            pair (x: x.k) (h: [
              (def "k" (
                h (
                  mark "k"
                  // {
                    includes = [
                      (mark "e")
                      "b"
                    ];
                  }
                )
              ))
            ])
          );
        };
        expected = {
          aFunction = both "f a";
          throughTwo = both "f a";
          finishedThroughTwo = both "r a";
          andItsList = both "e k a b";
        };
      };
    # What an aspect module writes into an element lies above what the element brought.
    test-a-module-writes-above-what-a-listed-value-brings =
      let
        # `n`: `r` taken over beside a function of the host
        half = n: h: [
          ({ config, ... }: def n config.aspects.r)
          (def n (h (mark n)))
        ];
        program =
          h: _:
          half "c" h
          ++ half "g" h
          ++ [
            ({ config, ... }: def "main" { includes = [ config.aspects.c ]; })
            ({ config, ... }: def "main" config.aspects.g)
          ];
      in
      {
        expr = readWith [
          ({ name, ... }: { nixos = lib.mkIf (lib.hasPrefix "[" name) { marks = [ "m" ]; }; })
        ] program;
        expected = both "r r c g m";
      };
  };
}
