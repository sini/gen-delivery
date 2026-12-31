# AN ASPECT DEFINED MORE THAN ONCE, one of its definitions a function of the user: a host has that
# one's part once for each of its users and the rest once, as in nixpkgs, where all of them are
# definitions of one aspect. `h0` has no user, `h1` has `ann`, `h2` has `bob` and `cat`. Contents
# are compared, never their order. Every row holds what Gen gives and what nixpkgs gives, with each
# function written as what it gives at that node.
{
  genDelivery,
  aspects,
  genMerge,
  nixpkgs,
  ...
}:
let
  inherit (nixpkgs) lib;
  inherit (lib) mkForce mkDefault mkIf;
  inherit (aspects) guard pred;
  hosts = [
    "h0"
    "h1"
    "h2"
  ];
  hostOf = {
    ann = "h1";
    bob = "h2";
    cat = "h2";
  };
  users = builtins.attrNames hostOf;
  nodes = hosts ++ users;
  isHost = n: builtins.elem n hosts;
  usersOf = n: if isHost n then builtins.filter (u: hostOf.${u} == n) users else [ n ];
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
  cnfWith = modules: {
    nodeKinds = [
      "host"
      "user"
    ];
    keySemantics.nixos.category = "class";
    keySemantics.home.category = "class";
    moduleArgs = {
      lib = true;
      config = true;
      options = true;
    };
    aspectModules = modules;
  };
  projected =
    modules: files:
    let
      cnf = cnfWith modules;
      values =
        (genMerge.evalModuleTree { } ([ ((aspects.mkAspectSchema cnf).mkAspectModule { }) ] ++ files))
        .config;
      entity = parent: key: identity: {
        inherit parent key identity;
        marked = false;
        bindings = { };
      };
      instances =
        aspects.instancesFor cnf values.aspects
          {
            suppliers =
              lib.listToAttrs (map (h: lib.nameValuePair (src "host" h) { host = h; }) hosts)
              // lib.listToAttrs (map (u: lib.nameValuePair (src "user" u) { user = u; }) users);
            containment =
              lib.genAttrs hosts (h: entity null "host" (src "host" h))
              // builtins.mapAttrs (u: h: entity h "user" (src "user" u)) hostOf;
            cuts = { };
          }
          (
            lib.genAttrs nodes (n: {
              members = [ "main" ];
              sources =
                if isHost n then
                  { host = src "host" n; }
                else
                  {
                    host = src "host" hostOf.${n};
                    user = src "user" n;
                  };
            })
          );
    in
    genDelivery.project {
      selectNodes =
        _:
        lib.genAttrs nodes (_: {
          aspects = [ "main" ];
        });
      inherit instances;
    } cnf values;
  inGen =
    modules: files:
    let
      p = projected modules files;
    in
    lib.genAttrs nodes (n: answer (marksOf (p.nodes.${n}.classes.nixos or [ ])));
  inNixpkgs =
    extra: files:
    let
      t = lib.types;
      aspect = t.submodule {
        imports = extra;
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
          modules = [
            {
              options.aspects = lib.mkOption { type = t.lazyAttrsOf aspect; };
              # an aspect whose functions give nothing here is there all the same
              config.aspects.x = { };
            }
          ]
          ++ files;
        }).config.aspects;
      # a name is one aspect, however often it is listed
      walk =
        seen: x:
        if builtins.isString x && builtins.elem x seen.names then
          seen
        else
          let
            v = if builtins.isString x then all.${x} else x;
          in
          builtins.foldl' walk {
            names = seen.names ++ lib.optional (builtins.isString x) x;
            values = seen.values ++ [ v ];
          } v.includes;
      reached =
        (walk {
          names = [ ];
          values = [ ];
        } "main").values;
    in
    marksOf (builtins.filter (m: m != null) (map (v: v.nixos) reached));
  # `program { h; u; .. }`: how a function of the host, one of the user (a list of definitions) and
  # a reference are written
  readWith =
    modules: program:
    let
      plain = [
        { aspects.r = mark "r"; }
        { aspects.s = mark "s"; }
      ];
    in
    {
      gen = inGen modules (
        plain
        ++ program {
          h = guard (pred.has "host");
          u = body: [ (guard (pred.has "user") body) ];
          one = n: body: [ (guard (pred.eq [ "user" ] n) body) ];
          ref =
            n:
            aspects.keyRef {
              origin = [ ];
              path = [ n ];
            };
        }
      );
      nixpkgs = lib.genAttrs nodes (
        n:
        answer (
          inNixpkgs modules (
            plain
            ++ program {
              h = body: body;
              u = body: map (_: body) (usersOf n);
              one = who: body: map (_: body) (builtins.filter (u: u == who) (usersOf n));
              ref = name: name;
            }
          )
        )
      );
    };
  read = readWith [ ];
  defs =
    name:
    map (value: {
      aspects.${name} = value;
    });
  given = f: ({ config, ... }: { aspects = f config.aspects; });
  words = xs: builtins.concatStringsSep " " (builtins.sort builtins.lessThan xs);
  # `rest` once at every node, `each` once for every user of it
  gives =
    rest: each:
    let
      row = lib.genAttrs nodes (n: words (rest ++ builtins.concatMap (_: each) (usersOf n)));
    in
    {
      gen = row;
      nixpkgs = row;
    };
  # where the aspect `x` stands, each beside the element `s`
  ways = {
    name =
      _: x:
      defs "x" x
      ++ defs "main" [
        {
          includes = [
            "x"
            "s"
          ];
        }
      ];
    reference =
      { ref, ... }:
      x:
      defs "x" x
      ++ defs "main" [
        {
          includes = [
            (ref "x")
            "s"
          ];
        }
      ];
    own = _: x: defs "main" (x ++ [ { includes = [ "s" ]; } ]);
    inFunction =
      { h, ... }:
      x:
      defs "x" x
      ++ defs "main" [
        (h {
          includes = [
            "x"
            "s"
          ];
        })
      ];
    taken =
      _: x:
      defs "x" x
      ++ defs "main" [ { includes = [ "s" ]; } ]
      ++ [
        (given (a: {
          main = a.x;
        }))
      ];
    chained =
      _: x:
      defs "x" x
      ++ defs "y" [
        { includes = [ "x" ]; }
        { }
      ]
      ++ defs "main" [
        {
          includes = [
            "y"
            "s"
          ];
        }
        { }
      ];
  };
  everyWay = x: builtins.mapAttrs (_: way: read (f: way f (x f))) ways;
  same = rest: each: builtins.mapAttrs (_: _: gives ([ "s" ] ++ rest) each) ways;
  k = mark "k";
  p = mark "p";
in
{
  flake.tests.each-definition-reaches-its-own = {
    # CONTROL: defined once. As the host's own aspect, or taken over, it stands beside a definition
    # of the host. RED there before, as below.
    test-one-definition = {
      expr = everyWay (f: f.u k);
      expected = same [ ] [ "k" ];
    };
    # RED before: the host's row was `s` in each way, the user's part gone without a word
    test-an-empty-one-beside-it = {
      expr = {
        after = everyWay (f: f.u k ++ [ { } ]);
        first = everyWay (f: [ { } ] ++ f.u k);
        both = everyWay (f: [ { } ] ++ f.u k ++ [ { } ]);
        description = everyWay (f: f.u k ++ [ { description = "d"; } ]);
      };
      expected = {
        after = same [ ] [ "k" ];
        first = same [ ] [ "k" ];
        both = same [ ] [ "k" ];
        description = same [ ] [ "k" ];
      };
    };
    test-content-beside-it = {
      expr = {
        after = everyWay (f: f.u k ++ [ p ]);
        first = everyWay (f: [ p ] ++ f.u k);
        host = everyWay (f: f.u k ++ [ (f.h p) ]);
        list = everyWay (f: f.u (k // { includes = [ "r" ]; }) ++ [ p ]);
      };
      expected = {
        after = same [ "p" ] [ "k" ];
        first = same [ "p" ] [ "k" ];
        host = same [ "p" ] [ "k" ];
        # `r` is one aspect, listed by one user's part or by both
        list = builtins.mapAttrs (
          _: _:
          let
            row = lib.genAttrs nodes (
              n:
              words (
                [
                  "p"
                  "s"
                ]
                ++ map (_: "k") (usersOf n)
                ++ lib.optional (usersOf n != [ ]) "r"
              )
            );
          in
          {
            gen = row;
            nixpkgs = row;
          }
        ) ways;
      };
    };
    # RED before: refused, with a message about the relation's own records
    test-two-functions-of-the-user = {
      expr = {
        alone = everyWay (f: f.u k ++ f.u (mark "q"));
        plain = everyWay (f: f.u k ++ [ p ] ++ f.u (mark "q"));
      };
      expected = {
        alone = same [ ] [ "k" "q" ];
        plain = same [ "p" ] [ "k" "q" ];
      };
    };
    # each for the user it names, and none of them for a user it does not
    test-each-for-one-user = {
      expr = read (f: ways.name f (f.one "ann" (mark "a") ++ f.one "cat" (mark "c") ++ f.u k ++ [ p ]));
      expected =
        let
          row = {
            h0 = "p s";
            h1 = "a k p s";
            h2 = "c k k p s";
            ann = "a k p s";
            bob = "k p s";
            cat = "c k p s";
          };
        in
        {
          gen = row;
          nixpkgs = row;
        };
    };
    # A priority on a whole class value or a whole list ranks among all definitions of the aspect,
    # whoever each is for. A class function stays.
    test-a-priority-ranks-among-them = {
      expr = {
        force = read (f: ways.name f (f.u k ++ [ { nixos = mkForce { marks = [ "f" ]; }; } ]));
        forceForUser = read (f: ways.name f (f.u { nixos = mkForce { marks = [ "f" ]; }; } ++ [ p ]));
        default = read (f: ways.name f (f.u k ++ [ { nixos = mkDefault { marks = [ "d" ]; }; } ]));
        defaultForUser = read (f: ways.name f (f.u { nixos = mkDefault { marks = [ "d" ]; }; } ++ [ p ]));
        forceOff = read (
          f:
          ways.name f (
            f.u k
            ++ [
              {
                nixos = mkIf false (mkForce {
                  marks = [ "f" ];
                });
              }
            ]
          )
        );
        forceList = read (
          f: ways.name f (f.u (k // { includes = [ "r" ]; }) ++ [ { includes = mkForce [ ]; } ])
        );
      };
      expected =
        let
          rows = none: users: gives' (n: if usersOf n == [ ] then none else users (usersOf n));
          gives' =
            f:
            let
              row = lib.genAttrs nodes (n: words ([ "s" ] ++ f n));
            in
            {
              gen = row;
              nixpkgs = row;
            };
        in
        {
          force = rows [ "f" ] (_: [ "f" ]);
          forceForUser = rows [ "p" ] (map (_: "f"));
          default = rows [ "d" ] (map (_: "k"));
          defaultForUser = rows [ "p" ] (_: [ "p" ]);
          forceOff = rows [ ] (map (_: "k"));
          forceList = rows [ ] (map (_: "k"));
        };
    };
    # The user's part writes another class only, and the host's default list is still listed.
    test-a-default-list-beside-another-class = {
      expr = read (
        f: ways.name f ([ { includes = mkDefault [ "r" ]; } ] ++ f.u { home.marks = [ "h" ]; })
      );
      expected = gives [ "r" "s" ] [ ];
    };
    # Each user's copy competes with the definitions beside it, and copies of equal priority are all
    # kept.
    test-equal-and-numbered-priorities = {
      expr =
        let
          at = n: marks: { nixos = lib.mkOverride n { inherit marks; }; };
          among = x: read (f: ways.name f (x f));
        in
        {
          stronger = among (
            f:
            f.u (at 40 [ "a" ])
            ++ [
              (at 60 [ "b" ])
              p
            ]
          );
          weaker = among (
            f:
            f.u (at 60 [ "a" ])
            ++ [
              (at 40 [ "b" ])
              p
            ]
          );
          equal = among (
            f:
            f.u (at 60 [ "a" ])
            ++ [
              (at 60 [ "b" ])
              p
            ]
          );
          forceBoth = among (
            f:
            f.u { nixos = mkForce { marks = [ "a" ]; }; }
            ++ [
              { nixos = mkForce { marks = [ "b" ]; }; }
              p
            ]
          );
          # what the outranked definition lists is content of its own, and stays
          keepsList = among (
            f: f.u (k // { includes = [ (mark "i") ]; }) ++ [ { nixos = mkForce { marks = [ "b" ]; }; } ]
          );
          # the priority stays in the aspect: `s`, listed beside it, is there in every row
          oneUser = among (f: f.one "ann" { nixos = mkForce { marks = [ "a" ]; }; } ++ f.u k ++ [ p ]);
        };
      expected =
        let
          row = f: rec {
            gen = lib.genAttrs nodes (n: words ([ "s" ] ++ f (usersOf n)));
            nixpkgs = gen;
          };
          a = map (_: "a");
        in
        {
          stronger = row (us: if us == [ ] then [ "b" ] else a us);
          weaker = row (_: [ "b" ]);
          equal = row (us: [ "b" ] ++ a us);
          forceBoth = row (us: [ "b" ] ++ a us);
          keepsList = row (us: [ "b" ] ++ map (_: "i") us);
          oneUser = row (us: if builtins.elem "ann" us then [ "a" ] else [ "p" ] ++ map (_: "k") us);
        };
    };
    # the aspect is one value, however many definitions it has, and listing it for being itself
    # changes nothing
    test-it-equals-itself = {
      expr = read (
        f:
        defs "x" (f.u k ++ [ { } ])
        ++ [
          (given (a: {
            main.includes =
              if a.x == a.x then
                [
                  "x"
                  "s"
                ]
              else
                [ "r" ];
          }))
        ]
      );
      expected = gives [ "s" ] [ "k" ];
    };
    # What throws below a class value nobody reads is not opened, and neither is what one holds
    # where only the list of a class is asked for.
    test-what-nobody-reads-stays-closed = {
      expr = {
        otherClass = read (f: ways.name f (f.u k ++ [ (p // { home.marks = throw "read"; }) ]));
        # the list of a class is as long as its elements are many, whatever a priority says of them
        spine = lib.genAttrs nodes (
          n:
          builtins.length
            (projected [ ] (
              ways.name { } [
                (guard (pred.has "user") k)
                { nixos.marks = throw "read"; }
              ]
              ++ [ { aspects.s = mark "s"; } ]
            )).nodes.${n}.classes.nixos
        );
      };
      expected = {
        otherClass = gives [ "p" "s" ] [ "k" ];
        spine = {
          h0 = 2;
          h1 = 3;
          h2 = 4;
          ann = 2;
          bob = 2;
          cat = 2;
        };
      };
    };
  };
}
