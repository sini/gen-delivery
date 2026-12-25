# ONE WALK, TWO VIEWS: what arrives at a node, and the records that say in which situation each content stands there.
#
# A part of the host is included by each user's function. Where the users' captured values differ, its own content arrives
# once, and what is below it arrives once per value. Each delivered line leads to its records (`recordIds`), and a record
# has one list of edges. A finished relation is read only: a part is left out in the declarations.
{
  aspects,
  genDelivery,
  genMerge,
  term,
  ...
}:
let
  fx = import ../binding-records-fixture.nix {
    inherit
      aspects
      genDelivery
      genMerge
      term
      ;
  };
  inherit (fx)
    run
    captures
    ofHost
    shows
    holds
    marked
    guard
    has
    ;
  inherit (aspects) pred;
  tree = {
    g = captures (holds [ "low" ]);
    low = ofHost (
      marked "low"
      // holds [
        "x"
        "y"
      ]
    );
    x = shows;
    y = ofHost (marked "y");
  };
  both = [
    "ann"
    "bob"
  ];
  two = run {
    users = both;
    own = both;
    inherit tree;
  };
  without =
    change:
    let
      r = run {
        users = both;
        own = both;
        tree = tree // change;
      };
    in
    {
      inherit (r) lines agree;
    };
  notAnn = pred.not (pred.eq [ "env" "name" ] "ann");
  line = l: r: {
    line = l;
    records = r;
  };
  copy = includes: marked "copy" // { name = "copy"; inherit includes; };
in
{
  flake.tests.binding-records = {
    test-each-captured-value-reaches-the-part-below = {
      expr = {
        inherit (two) lines agree;
        records = two.withRecords two.projected "h" "T";
      };
      expected = {
        agree = true;
        lines = [
          [ "low" ]
          [ "ann" ]
          [ "bob" ]
          [ "y" ]
        ];
        records = [
          (line [ "low" ] [
            "low+env=ann"
            "low+env=bob"
          ])
          (line [ "ann" ] [ "x" ])
          (line [ "bob" ] [ "x" ])
          (line [ "y" ] [ "y" ])
        ];
      };
    };
    # Nothing differs: one record under the content's own id, so no id of its own is made.
    test-equal-values-make-no-record-of-their-own = {
      expr =
        let
          r = run {
            users = both;
            inherit tree;
          };
        in
        {
          inherit (r) lines;
          own = r.relation.recordOf.h or "none published";
        };
      expected = {
        lines = [
          [ "low" ]
          [ "h" ]
          [ "y" ]
        ];
        own = { };
      };
    };
    # Only kim sets a value, the host does not. `g` takes it and `k` does not, and both include `low`, so kim stands in both
    # of its records, eve and zed in one. RED (a record placed by one of its occurrences, not the least): the records,
    # joined in their order, say another order than `arrives`.
    test-records-stand-in-the-order-of-what-arrives = {
      expr =
        let
          r = run {
            users = [
              "eve"
              "kim"
              "zed"
            ];
            own = [ "kim" ];
            hostSets = false;
            members = [
              "g"
              "k"
            ];
            tree = tree // {
              k = guard (has "user") (holds [ "low" ]);
              low = ofHost (marked "low" // holds [ "x" ]);
              # served with the value or without it
              x = guard (pred.any [
                (has "env")
                (has "host")
              ]) { T.marks = [ "x" ]; };
            };
          };
        in
        {
          inherit (r) agree lines;
        };
      expected = {
        agree = true;
        lines = [
          [ "low" ]
          [ "x" ]
          [ "x" ]
        ];
      };
    };
    # RED (`forward` passing `recordIds` on unchanged): the lines that stay show another line's records.
    test-a-forwarded-line-takes-its-records-along = {
      expr =
        let
          p = two.forwarded two.first;
        in
        {
          ann = two.withRecords p "ann" "S";
          bundle =
            let
              at = two.withRecords p "h" "T";
            in
            if builtins.isList at then (builtins.elemAt at 4).records else at;
        };
      expected = {
        ann = [
          (line [ "ann" ] [ "x" ])
          (line [ "s-y" ] [ "y" ])
        ];
        bundle = null;
      };
    };
    test-one-line-for-equal-copies-has-the-records-of-every-holder = {
      expr =
        let
          r = run {
            users = both;
            tree = {
              g = guard (has "user") (marked "g" // holds [ (copy [ "part" ]) ]);
              part = guard (has "user") { T = fx.read "user"; };
            };
          };
        in
        if r.projected ? recordIds then
          builtins.sort (a: b: a.line < b.line) (r.withRecords r.projected "h" "T")
        else
          "no records";
      expected = [
        (line [ "ann" ] [ "part" ])
        (line [ "bob" ] [ "part" ])
        (line [ "copy" ] [
          "g"
          "g"
        ])
        (line [ "g" ] [ "g" ])
        (line [ "g" ] [ "g" ])
      ];
    };
    # Each user's copy holds a part written inside it. Such a copy is its instance's own, so both arrive, each with its part.
    test-copies-holding-a-written-part-each-arrive = {
      expr =
        (run {
          users = both;
          tree.g = guard (has "user") (holds [ (copy [ (guard (has "user") { T = fx.read "user"; }) ]) ]);
        }).lines;
      expected = [
        [ "copy" ]
        [ "copy" ]
        [ "ann" ]
        [ "bob" ]
      ];
    };
    # The holders are parts written inside a host part, one per user, so only a written site leads to them. RED (the order of
    # the holders read off named sites alone): the receiver is refused.
    test-a-repeated-copy-below-a-written-part-keeps-every-part = {
      expr =
        (run {
          users = both;
          tree = {
            g = ofHost (holds [ (guard (has "user") (holds [ (copy [ "part" ]) ])) ]);
            part = guard (has "user") { T = fx.read "user"; };
          };
        }).lines;
      expected = [
        [ "copy" ]
        [ "ann" ]
        [ "bob" ]
      ];
    };
    # Every way to leave a part out acts before the walk, so both views lose it.
    test-a-part-left-out-is-in-neither-view = {
      expr = {
        list = without { low = ofHost (marked "low" // holds [ "y" ]); };
        condition = without {
          x = guard (fx.all [
            (has "env")
            notAnn
          ]) { T.marks = [ "x" ]; };
        };
        above = without {
          g = guard (fx.all [
            (has "user")
            (has "env")
            notAnn
          ]) (holds [ "low" ]);
        };
      };
      expected = {
        list = {
          agree = true;
          lines = [
            [ "low" ]
            [ "y" ]
          ];
        };
        condition = {
          agree = true;
          lines = [
            [ "low" ]
            [ "x" ]
            [ "y" ]
          ];
        };
        above = {
          agree = true;
          lines = [
            [ "low" ]
            [ "bob" ]
            [ "y" ]
          ];
        };
      };
    };
    # A part without arguments has no record: it stands at places, each with its own edges.
    test-a-plain-part-is-listed-per-place = {
      expr =
        let
          r = run {
            users = both;
            own = both;
            tree = tree // {
              low = ofHost (marked "low" // holds [ "p" ]);
              p = marked "p" // holds [ "x" ];
            };
          };
          places = r.relation.placedAt.h.p or [ ];
        in
        {
          places = builtins.length places;
          edges = map (x: builtins.length x.edges.x) places;
          differ = builtins.length places == 2 && (builtins.head places).edges != (builtins.elemAt places 1).edges;
        };
      expected = {
        places = 2;
        edges = [
          1
          1
        ];
        differ = true;
      };
    };
    # Two plain parts hold one named value, reached for ann and for bob. RED (the repeat dropped with what it
    # holds): bob's part is missing without a message.
    test-equal-copies-in-plain-parts-never-lose-a-part = {
      expr =
        let
          only = u: xs: guard (fx.all [
            (has "user")
            (pred.eq [ "user" "name" ] u)
          ]) (holds xs);
          value = copy [
            (only "ann" [ (marked "for-ann") ])
            (only "bob" [ (marked "for-bob") ])
          ];
          r = run {
            users = both;
            tree = {
              g = holds [
                (only "ann" [ "p" ])
                (only "bob" [ "q" ])
              ];
              p = holds [ value ];
              q = holds [ value ];
            };
          };
        in
        (builtins.tryEval (builtins.deepSeq r.lines "served")).value;
      expected = false;
    };
    # A finished relation is an observation. Editing a record changes nothing that is delivered.
    test-an-edited-record-changes-no-line = {
      expr =
        let
          bare = two.relation // {
            nestedAt = builtins.mapAttrs (_: builtins.mapAttrs (_: _: { })) two.relation.nestedAt;
          };
        in
        two.linesOf (two.from bare) "h" "T" == two.lines;
      expected = true;
    };
  };
}
