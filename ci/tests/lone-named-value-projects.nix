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
