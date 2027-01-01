# A NAMED VALUE WRITTEN SEVERAL TIMES IS COUNTED ONCE BY BOTH VIEWS, ALSO WHERE THE IDENTITY MINT REFUSES IT.
#
# A value holding a path, a package, a function or a float at 2^53 has no digest. Its copies in one instance
# are one class (gen-aspects), which `project` reads as their id. `membershipGraph` names its items by the
# written position and compares the copies, so it asks for that class too. RED where the comparison is the
# digest's alone: `membershipGraph` holds every copy and `project` one.
#
# Every program is read three ways and in both list orders (`../cuts-fixture.nix`): the names delivered,
# the ids with their copy numbers, and their order, which must be one in the membership graph, the
# content graph, `project` and `realize`.
{
  aspects,
  doorOver,
  genDelivery,
  genMerge,
  ...
}:
let
  F = import ../cuts-fixture.nix {
    inherit
      aspects
      doorOver
      genDelivery
      genMerge
      ;
  };
  inherit (F) cut inc m;
  inherit (aspects) guard pred;

  strings = genMerge.mkOption {
    type = genMerge.types.listOf genMerge.types.raw;
    default = [ ];
  };
  # reads `marks` and never `held`
  marks =
    t:
    if t == null then
      [ ]
    else
      (genMerge.evalModuleTree { } [
        {
          options.marks = strings;
          options.held = strings;
        }
        t
      ]).config.marks;
  text = builtins.concatStringsSep " ";

  # The published record walked from its roots, breadth first.
  walk =
    g:
    map (x: g.items.${x.key}) (
      builtins.genericClosure {
        startSet = map (key: { inherit key; }) g.roots;
        operator = x: map (key: { inherit key; }) g.items.${x.key}.successors;
      }
    );
  # The names delivered at `h`, or every reading where they differ.
  read =
    r:
    let
      rows = g: builtins.filter (i: (i.entry.T or null) != null) (walk g);
      member = rows r.projected.membershipGraph.h;
      names = es: builtins.concatMap (i: marks i.entry.T) es;
      readings = {
        membership = {
          marks = names member;
          ids = map (i: i.eid) member;
        };
        content = {
          marks = names (rows r.projected.contentGraph.h);
          ids = map (i: i.eid) (rows r.projected.contentGraph.h);
        };
        project = {
          marks = builtins.concatMap marks r.projected.nodes.h.classes.T;
          ids = r.projected.nodes.h.elementIds.T;
        };
        realize = {
          marks =
            (genDelivery.realize { } {
              T = { modules, ... }: builtins.concatMap marks modules;
            } r.projected).T.h;
          ids = r.projected.nodes.h.elementIds.T;
        };
      };
      inherit (readings) project;
    in
    if builtins.all (v: v == project) (builtins.attrValues readings) then
      text (F.sort project.marks)
    else
      builtins.mapAttrs (_: v: text v.marks) readings;
  both = F.inBoth read;

  # Each holds one thing the mint refuses. Bound once: the copies of one value are one value.
  shared = x: x;
  held = {
    path = ./two-views-one-count.nix;
    package = derivation {
      name = "held";
      system = "x86_64-linux";
      builder = "/bin/sh";
    };
    function = shared;
    float = 9007199254740992.0;
  };
  named =
    name: x: extra:
    {
      inherit name;
      T = {
        marks = [ name ];
        held = [ x ];
      };
    }
    // extra;

  # Host `h` lists `list`; the function `f` holds `written`; `defs` are the other aspects.
  program = list: defs: written: o: {
    scopes.h = o list;
    fns.f = { host, ... }: m "f" // inc (o written);
    defs = [
      (builtins.mapAttrs (_: a: if a ? includes then a // { includes = o a.includes; } else a) defs)
    ];
  };
  alone = written: both (program [ "f" ] { } written);
  twin = inc [ ({ name = "n"; } // m "n") ];
  statics = {
    a = twin;
    b = twin;
    q = m "q";
  };
  beside =
    written:
    both (
      program [
        "a"
        "b"
        "f"
      ] statics written
    );

  # every kind, one program each
  each = f: builtins.mapAttrs (_: x: f (named "p" x { })) held;
  all = v: builtins.mapAttrs (_: _: v) held;

  v = m "v" // {
    name = "v";
  };
  w = m "w" // {
    name = "w";
  };
  staticCopies =
    includes: expected:
    let
      r = F.run {
        keyed = false;
        scopes.h = [ "a" ];
        defs = [ { a = inc includes; } ];
      };
      readGraph =
        p:
        let
          g = p.membershipGraph.h;
          names = items: text (F.sort (builtins.concatMap (i: marks (i.entry.T or null)) items));
        in
        {
          content = names (builtins.attrValues p.contentGraph.h.items);
          membership = names (builtins.attrValues g.items);
          addressed = names (map g.itemAt (builtins.attrNames g.items));
        };
      want = {
        content = expected;
        membership = expected;
        addressed = expected;
      };
    in
    {
      expr = {
        static = readGraph (r.projectWith { });
        instances = readGraph r.projected;
      };
      expected = {
        static = want;
        instances = want;
      };
    };
in
{
  flake.tests.two-views-one-count.test-static-twice = staticCopies [ v v ] "v";
  flake.tests.two-views-one-count.test-static-three-times = staticCopies [ v v v ] "v";
  flake.tests.two-views-one-count.test-static-beside-another = staticCopies [ v w v ] "v w";

  flake.tests.two-views-one-count.test-twice-and-three-times = {
    expr = {
      twice = each (
        p:
        alone [
          p
          p
        ]
      );
      thrice = each (
        p:
        alone [
          p
          p
          p
        ]
      );
      # CONTROL: written once
      once = each (p: alone [ p ]);
    };
    expected = {
      twice = all "f p";
      thrice = all "f p";
      once = all "f p";
    };
  };

  flake.tests.two-views-one-count.test-beside-a-lone-value-and-static-copies = {
    expr = {
      lone = each (
        p:
        alone [
          p
          p
          (named "r" shared { })
        ]
      );
      static = each (
        p:
        beside [
          p
          p
        ]
      );
      staticAndLone = each (
        p:
        beside [
          p
          (named "r" shared { })
          p
        ]
      );
    };
    expected = {
      lone = all "f p r";
      static = all "f n p";
      staticAndLone = all "f n p r";
    };
  };

  # One instance per user, and a value of one instance is not a value of another: two, in both views.
  flake.tests.two-views-one-count.test-in-a-function-for-each-user = {
    expr = each (
      p:
      beside [
        (
          { user, ... }:
          inc [
            p
            p
          ]
        )
      ]
    );
    expected = all "f n p p";
  };

  flake.tests.two-views-one-count.test-with-parts-and-cuts = {
    expr =
      let
        part = x: named "p" x { includes = [ "q" ]; };
        twice = x: [
          (part x)
          (part x)
        ];
        onTop =
          x:
          both (
            program [ "top" ] (
              statics
              // {
                top =
                  inc [
                    "a"
                    "b"
                    "f"
                  ]
                  // cut [ "q" ];
              }
            ) (twice x)
          );
      in
      {
        parts = builtins.mapAttrs (_: x: beside (twice x)) held;
        cutAbove = builtins.mapAttrs (_: onTop) held;
        cutBeside = builtins.mapAttrs (
          _: x:
          both (
            program [
              "a"
              "b"
              "f"
            ] (statics // { a = twin // cut [ "q" ]; }) (twice x)
          )
        ) held;
        guardedPart = each (
          p:
          let
            v = p // {
              includes = [ "w" ];
            };
          in
          both (
            program [ "f" ] { w = guard (pred.has "host") (m "w"); } [
              v
              v
            ]
          )
        );
      };
    expected = {
      parts = all "f n p q";
      cutAbove = all "f n p";
      cutBeside = all "f n p q";
      guardedPart = all "f p w";
    };
  };

  # CONTROL: values that differ are two, and two functions written apart are two.
  flake.tests.two-views-one-count.test-different-values-stay-two = {
    expr = {
      functions = alone [
        (named "p" (x: x) { })
        (named "p" (x: x) { })
      ];
      paths = alone [
        (named "p" ./two-views-one-count.nix { })
        (named "p" ./cuts.nix { })
      ];
      floats = alone [
        (named "p" 9007199254740992.0 { })
        (named "p" 9007199254740994.0 { })
      ];
      kinds = alone [
        (named "p" held.path { })
        (named "p" held.function { })
      ];
    };
    expected = {
      functions = "f p p";
      paths = "f p p";
      floats = "f p p";
      kinds = "f p p";
    };
  };

  # A class is closed over `==`, which above 2^53 is not transitive: the two integers differ and the float
  # equals both, so the three are one class. RED where the two views compare the copies pair by pair: the
  # graph holds two where the float is not written between the integers.
  flake.tests.two-views-one-count.test-the-class-is-the-one-project-reads = {
    expr =
      let
        v =
          x:
          named "p" shared { }
          // {
            T = {
              marks = [ "p" ];
              held = [
                shared
                x
              ];
            };
          };
        low = v 9007199254740992;
        high = v 9007199254740993;
        float = v 9007199254740992.0;
      in
      {
        between = alone [
          low
          float
          high
        ];
        after = alone [
          low
          high
          float
        ];
        # CONTROL: without the float the integers are two
        integers = alone [
          low
          high
        ];
      };
    expected = {
      between = "f p";
      after = "f p";
      integers = "f p p";
    };
  };

  # What is written in a repeat does not count, and copies are one class by a chain: the float equals both
  # integers, so the three `p` are one though the first two differ. A derivation is compared by its output path
  # alone, so nothing else in it says that two are two. RED where unlike values, or unlike lists, inside two
  # copies are taken to prove it: the graph holds a `q` more than `project`.
  flake.tests.two-views-one-count.test-what-a-repeat-holds-does-not-count = {
    expr =
      let
        q = x: named "q" x { };
        p = xs: named "p" shared { includes = xs; };
        drv =
          xs:
          m "d"
          // {
            name = "d";
            type = "derivation";
            outPath = "/d";
            includes = xs;
          };
        low = 9007199254740992;
        high = 9007199254740993;
        float = 9007199254740992.0;
      in
      {
        chain = alone [
          (p [ (q low) ])
          (p [ (q high) ])
          (p [ (q float) ])
          (q 7)
        ];
        values = alone [
          (drv [ (q 1) ])
          (drv [ (q 2) ])
          (q 7)
        ];
        lists = alone [
          (drv [ (q 1) ])
          (drv [ ])
          (q 7)
        ];
        inside = alone [
          (p [ (drv [ (q 1) ]) ])
          (p [ (drv [ ]) ])
          (q 7)
        ];
        # CONTROL: no third copy joins the two
        two = alone [
          (p [ (q low) ])
          (p [ (q high) ])
          (q 7)
        ];
      };
    # of two derivations with one output path the first written counts, with what it holds
    expected = {
      chain = "f p q q";
      values = "d f q q";
      lists = {
        written = "d f q q";
        reversed = "d f q";
      };
      inside = {
        written = "d f p q q";
        reversed = "d f p q";
      };
      two = "f p p q q q";
    };
  };

  # The value's list is never read: the function sorts before it, so no digest reaches it, and the copies
  # are one value, so comparing them opens no element. CONTROL: the same value written once.
  flake.tests.two-views-one-count.test-an-unread-leaf-stays-unread = {
    expr =
      let
        p = {
          name = "p";
          T = {
            marks = [ "p" ];
            a = shared;
            big = [ ({ }).gone ];
          };
        };
        count =
          written:
          F.inBoth (
            r:
            let
              inherit (r.projected.membershipGraph.h) items;
            in
            {
              membership = builtins.length (
                builtins.filter (k: (items.${k}.entry.T or null) != null) (builtins.attrNames items)
              );
              project = builtins.length r.projected.nodes.h.classes.T;
            }
          ) (program [ "f" ] { } written);
      in
      {
        twice = count [
          p
          p
        ];
        once = count [ p ];
      };
    expected =
      let
        two = {
          membership = 2;
          project = 2;
        };
      in
      {
        twice = two;
        once = two;
      };
  };

  # A COMPARISON THAT CANNOT BE MADE refuses `items` of its node and no other node's (the refusal itself is in
  # `ci/tests-error.nix`, what `itemAt` still answers in `one-name-is-asked-alone.nix`). Host `h` lists `f` and `z`, host `k` lists `z` alone. CONTROL: a leaf that
  # throws catchably compares unequal, and everything is answered.
  flake.tests.two-views-one-count.test-the-other-node-and-a-catchable-leaf-answer =
    let
      v = leaf: {
        name = "p";
        T = {
          marks = [ "p" ];
          a = shared;
          big = [ leaf ];
        };
      };
      build =
        leaf:
        F.run {
          scopes = {
            h = [
              "f"
              "z"
            ];
            k = [ "z" ];
          };
          fns.f =
            { host, ... }:
            m "f"
            // inc [
              (v (leaf 0))
              (v (leaf 1))
              "y"
            ];
          defs = [
            {
              y = m "y";
              z = m "z" // inc [ "zz" ];
              zz = m "zz";
            }
          ];
        };
      named =
        t:
        if t == null then
          [ ]
        else
          (genMerge.evalModuleTree { } [
            {
              options.marks = strings;
              options.a = genMerge.mkOption {
                type = genMerge.types.raw;
                default = null;
              };
              options.big = strings;
            }
            t
          ]).config.marks;
      members =
        r: h:
        let
          inherit (r.projected.membershipGraph.${h}) items;
        in
        text (
          F.sort (builtins.concatMap (k: named (items.${k}.entry.T or null)) (builtins.attrNames items))
        );
      cannot = build (_: ({ }).gone);
      catchable = build (_: throw "gen-delivery test: the leaf was read");
    in
    {
      expr = {
        otherNode = members cannot "k";
        otherIds = builtins.length cannot.projected.nodes.k.elementIds.T;
        membership = members catchable "h";
        project = text (F.sort (builtins.concatMap named catchable.projected.nodes.h.classes.T));
      };
      expected = {
        otherNode = "z zz";
        otherIds = 2;
        membership = "f p p y z zz";
        project = "f p p y z zz";
      };
    };

  # Static copies of one value, built apart, on aspects nobody lists: a value the mint refuses joins no
  # static class, so asking its class compares none of them. RED with gen-aspects comparing them: the
  # membership graph aborts with "attribute 'gone' missing". (`project` reads them.)
  flake.tests.two-views-one-count.test-static-copies-nobody-lists-stay-uncompared = {
    expr =
      let
        v = leaf: {
          name = "p";
          T = {
            marks = [ "p" ];
            a = shared;
            big = [ leaf ];
          };
        };
        unreadable = _: v ({ }).gone;
        one = v 1;
      in
      F.inBoth
        (
          r:
          let
            inherit (r.projected.membershipGraph.h) items;
          in
          builtins.length (
            builtins.filter (k: (items.${k}.entry.T or null) != null) (builtins.attrNames items)
          )
        )
        (
          program [ "f" ]
            {
              x.includes = [ (unreadable 0) ];
              y.includes = [ (unreadable 1) ];
            }
            [
              one
              one
            ]
        );
    expected = 2;
  };
}
