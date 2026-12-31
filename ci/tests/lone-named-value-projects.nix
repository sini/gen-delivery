# A NAMED VALUE THAT STANDS ALONE IN AN APPLIED BODY IS PROJECTED AS THE MEMBERSHIP GRAPH SAYS.
#
# `project` names such a value by its address and keeps the copies of a name under its class id. Where
# another name is delivered in equal copies, the copies are compared, and every kept copy is looked up
# among its own. Every cell is one program read three ways (`membershipGraph`, `project`, `realize`) and in
# both list orders (`../cuts-fixture.nix`). RED where a lookup reads the address: the run aborts with a
# missing attribute, which no cell can catch.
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
  inherit (F)
    both
    cut
    inc
    m
    ;
  inherit (aspects) guard pred;
  named = n: extra: { name = n; } // m n // extra;
  twin = inc [ (named "n" { }) ];
  # Host `h` lists `list`; the function `f` holds `held`; `defs` are the other aspects.
  program = list: defs: held: o: {
    scopes.h = o list;
    fns.f = { host, ... }: m "f" // inc held;
    defs = [
      (builtins.mapAttrs (_: a: if a ? includes then a // { includes = o a.includes; } else a) defs)
    ];
  };
  two = {
    a = twin;
    b = twin;
  };
  three = two // {
    c = twin;
  };
  list = [
    "a"
    "b"
    "f"
  ];
  p = named "p" { };
  part = named "p" { includes = [ "q" ]; };
  withQ = two // {
    q = m "q";
  };
  # `p` is delivered beside the equal copies of `n`.
  beside = held: both (program list two held);
  # The record's ids, and the ids of what `project` delivers, for the class `T`.
  ids =
    held:
    let
      r = F.run (program list two held (xs: xs));
      inherit (r.projected.membershipGraph.h) items;
      sorted = es: F.sort (map builtins.toJSON es);
      record = sorted (
        map (k: items.${k}.eid) (
          builtins.filter (k: F.marksOf (items.${k}.entry.T or null) != [ ]) (builtins.attrNames items)
        )
      );
    in
    sorted r.projected.nodes.h.elementIds.T == record;
in
{
  flake.tests.lone-named-value-projects.test-beside-two-and-three-equal-copies = {
    expr = {
      two = beside [ p ];
      three = both (
        program [
          "a"
          "b"
          "c"
          "f"
        ] three [ p ]
      );
      functionFirst = both (
        program [
          "f"
          "a"
          "b"
        ] two [ p ]
      );
      twoAlone = beside [
        p
        (named "r" { })
      ];
    };
    expected = {
      two = "f n p";
      three = "f n p";
      functionFirst = "f n p";
      twoAlone = "f n p r";
    };
  };

  flake.tests.lone-named-value-projects.test-inside-a-function-for-each-user = {
    expr = {
      # one value per user, each alone at its name
      own = beside [ ({ user, ... }: inc [ (named user { }) ]) ];
      below = beside [ ({ user, ... }: m user // inc [ (named "of-${user}" { }) ]) ];
      # one name from both users: the control, not alone
      equal = beside [ ({ user, ... }: inc [ p ]) ];
    };
    expected = {
      own = "ann bob f n";
      below = "ann bob f n of-ann of-bob";
      equal = "f n p";
    };
  };

  flake.tests.lone-named-value-projects.test-holding-a-part = {
    expr = {
      static = both (program list withQ [ part ]);
      inline = beside [ (named "p" { includes = [ (named "s" { }) ]; }) ];
      function = beside [ (named "p" { includes = [ ({ user, ... }: m user) ]; }) ];
      guarded = both (program list (two // { q = guard (pred.has "user") (m "q"); }) [ part ]);
      heldByTheCopiesToo = both (
        program list (
          withQ
          // {
            a = inc [ (named "n" { includes = [ "q" ]; }) ];
            b = inc [ (named "n" { includes = [ "q" ]; }) ];
          }
        ) [ part ]
      );
    };
    expected = {
      static = "f n p q";
      inline = "f n p s";
      function = "ann bob f n p";
      # one `q` for each user
      guarded = "f n p q q";
      heldByTheCopiesToo = "f n p q";
    };
  };

  # A cut takes the part out below the aspect that writes it, and nowhere else.
  flake.tests.lone-named-value-projects.test-under-a-cut = {
    expr = {
      beside = both (program list (withQ // { a = twin // cut [ "q" ]; }) [ part ]);
      above = both (
        program [ "top" ] (
          withQ
          // {
            top =
              inc [
                "a"
                "b"
                "f"
              ]
              // cut [ "q" ];
          }
        ) [ part ]
      );
      onTheValue = both (program list withQ [ (part // cut [ "q" ]) ]);
    };
    expected = {
      beside = "f n p q";
      above = "f n p";
      onTheValue = "f n p";
    };
  };

  # CONTROL: a value whose name is one of the copies' names is not alone, and moves nothing here.
  flake.tests.lone-named-value-projects.test-under-the-copies-name = {
    expr = {
      equal = beside [ (named "n" { }) ];
      other = beside [ (named "n" { T.marks = [ "other" ]; }) ];
      perUser = beside [ ({ user, ... }: inc [ (named "n" { T.marks = [ user ]; }) ]) ];
    };
    expected = {
      equal = "f n";
      other = "f n other";
      perUser = "ann bob f n";
    };
  };

  flake.tests.lone-named-value-projects.test-the-ids-are-the-records = {
    expr = {
      one = ids [ p ];
      perUser = ids [ ({ user, ... }: inc [ (named user { }) ]) ];
    };
    expected = {
      one = true;
      perUser = true;
    };
  };

  # The lone value holds a leaf that cannot be read, under a field nobody reads. It is alone at its name,
  # so comparing the copies of `n` computes no digest of it. RED where the group is keyed by the class id:
  # `project` aborts with "attribute 'gone' missing". Beside it, a leaf that throws catchably, and the
  # CONTROL: the unreadable leaf without the copies.
  flake.tests.lone-named-value-projects.test-an-unread-leaf-stays-unread = {
    expr =
      let
        holding =
          leaf:
          named "p" {
            T = {
              marks = [ "p" ];
              big = [ leaf ];
            };
          };
        unreadable = holding ({ }).gone;
        strings = genMerge.mkOption {
          type = genMerge.types.listOf genMerge.types.raw;
          default = [ ];
        };
        # reads `marks` and never `big`
        marks =
          t:
          if t == null then
            [ ]
          else
            (genMerge.evalModuleTree { } [
              {
                options.marks = strings;
                options.big = strings;
              }
              t
            ]).config.marks;
        read =
          r:
          let
            inherit (r.projected.membershipGraph.h) items;
          in
          {
            membership = F.sort (
              builtins.concatMap (k: marks (items.${k}.entry.T or null)) (builtins.attrNames items)
            );
            project = F.sort (builtins.concatMap marks r.projected.nodes.h.classes.T);
            realize =
              F.sort
                (genDelivery.realize { } {
                  T = { modules, ... }: builtins.concatMap marks modules;
                } r.projected).T.h;
          };
      in
      {
        besideCopies = F.inBoth read (program list two [ unreadable ]);
        catchable = F.inBoth read (
          program list two [ (holding (throw "gen-delivery test: the leaf was read")) ]
        );
        alone = F.inBoth read (
          program [
            "a"
            "f"
          ] { a = twin; } [ unreadable ]
        );
      };
    expected =
      let
        all = v: {
          membership = v;
          project = v;
          realize = v;
        };
      in
      {
        besideCopies = all [
          "f"
          "n"
          "p"
        ];
        catchable = all [
          "f"
          "n"
          "p"
        ];
        alone = all [
          "f"
          "n"
          "p"
        ];
      };
  };

  # CONTROL for the other view: the membership graph names its items by position, so its copy numbers are
  # counted over class ids. `twill`'s two integers differ and `skein`'s float makes them one id. RED where
  # both views count by the item id: the graph's later copy loses its number.
  flake.tests.lone-named-value-projects.test-the-graph-numbers-differing-copies = {
    expr =
      let
        twill = x: {
          name = "twill";
          T.counts = [ x ];
        };
        r = F.run {
          scopes = {
            h = [ ];
            bolt = [ "bolt" ];
            skein = [ "skein" ];
          };
          defs = [
            {
              bolt.includes = [
                (twill 9007199254740993)
                (twill 9007199254740992)
              ];
              skein.includes = [ (twill 9007199254740992.0) ];
            }
          ];
        };
        inherit (r.projected.membershipGraph.bolt) items;
        numbers = es: F.sort (map (e: toString (e.copy or 0)) es);
      in
      {
        project = numbers r.projected.nodes.bolt.elementIds.T;
        membership = numbers (map (k: items.${k}.eid) (builtins.attrNames items));
      };
    expected = {
      project = [
        "0"
        "1"
      ];
      membership = [
        "0"
        "0"
        "1"
      ];
    };
  };

  # Nobody lists `boom`, so it is not opened; listed, it is (the control).
  flake.tests.lone-named-value-projects.test-an-unasked-aspect-stays-unread = {
    expr =
      let
        unread = two // {
          boom = {
            T = throw "gen-delivery test: `boom` was read";
          };
        };
      in
      {
        unlisted = both (program list unread [ p ]);
        listed = both (program (list ++ [ "boom" ]) unread [ p ]);
      };
    expected = {
      unlisted = "f n p";
      listed = "REFUSED";
    };
  };
}
