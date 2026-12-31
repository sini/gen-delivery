# A HOST WITH TWO COPIES OF ONE NAME THAT CANNOT BE COMPARED, IN EVERY FORM THE TABLE TREATS APART. Outside
# ./tests, since every file there is a test module.
#
# `program name leaf` builds a program of `programs`. With `leaf = "unreadable"` a comparison of the two `p`
# aborts; with `"readable"` it finds them equal. Host `h` lists `top` and `z`, `top` lists the function `f`
# and `y`, and host `k` lists `z` alone.
{
  aspects,
  doorOver,
  genDelivery,
  genMerge,
}:
let
  F = import ./cuts-fixture.nix {
    inherit
      aspects
      doorOver
      genDelivery
      genMerge
      ;
  };
  inherit (F) cut inc m;
  inherit (aspects) guard pred;

  raw = genMerge.mkOption {
    type = genMerge.types.listOf genMerge.types.raw;
    default = [ ];
  };
  # reads `marks` alone
  marks =
    t:
    if t == null then
      ""
    else
      F.words
        (genMerge.evalModuleTree { } [
          {
            options.marks = raw;
            options.before = raw;
            options.call = raw;
            options.leaf = raw;
          }
          t
        ]).config.marks;

  # One function every copy holds: the mint, which reads by name, refuses each before its `leaf`, and a
  # comparison goes on past it to the leaf.
  shared = [ (x: x) ];
  named =
    name: mark: extra:
    { inherit name; } // m mark // extra;
  s = named "s" "s";
  q = named "q";
  perUser = xs: { user, ... }: inc xs;
  derived =
    includes:
    m "d"
    // {
      name = "d";
      type = "derivation";
      outPath = "/d";
      inherit includes;
    };
  holding =
    x:
    q "q1" {
      T = {
        marks = [ "q1" ];
        leaf = [ x ];
      };
    };
  # a `q` whose name is written here, not where every other is
  elsewhere = {
    name = "q";
  }
  // m "q1";
  around = one: two: [
    (q "q0" { })
    one
    two
    (q "q2" { })
    (named "r" "r1" { })
    (named "r" "r2" { })
  ];
  # a guard placed where the value is written, so each aspect that writes it has instances of its own
  guarded = s (inc [ (guard (pred.has "user") (m "in")) ]);
in
rec {
  # `f`: what the function lists, given `p`. `own`: what the program asks beside the readings every one has,
  # with the keys `f` leads to; a key is opaque, and only these are followed.
  programs = {
    applied.f = p: [
      (p { })
      (p { })
    ];
    static = {
      f = _: [ ];
      defs = p: {
        a = inc [ (p { }) ];
        b = inc [ (p { }) ];
      };
      top = [
        "a"
        "b"
      ];
    };
    # the second copy aborts before the mint refuses it, so its digest cannot be read
    digest.f = p: [
      (p { })
      (p { early = true; })
    ];
    cut = {
      f = p: [
        (p (inc [ "y" ]))
        (p (inc [ "y" ]))
        "x0"
      ];
      cuts = [ "x0" ];
      own = a: { p = a.leads (a.key 0); };
    };
    # the first copy stands below what cuts `x0`, the second does not: where they are one, it leads to `x0`
    cutAboveOne.f = p: [
      (cut [ "x0" ] // inc [ (p (inc [ "x0" ])) ])
      (p (inc [ "x0" ]))
    ];
    parts.f = p: [
      (p { })
      (p { })
      (perUser [ (s (inc [ "w" ])) ])
    ];
    parts.own = a: { s = a.leads (a.nth 0 (a.key 2)); };
    # the same twice for each user, after an unlike `s`
    partsTwice.f = p: [
      (p { })
      (p { })
      (perUser [
        (named "s" "other" { })
        (s (inc [ "w" ]))
        (s (inc [ "w" ]))
      ])
    ];
    partsTwice.own = a: {
      s = a.leads (a.nth 1 (a.key 2));
      w = a.instances "w";
    };
    partsOfP.f = p: [
      (perUser [
        (p (inc [ "w" ]))
        (p (inc [ "w" ]))
      ])
    ];
    partsOfP.own = a: { w = a.instances "w"; };
    nested.f = p: [
      (p (inc [ (q "q1" { }) ]))
      (p (inc [ (q "q1" { }) ]))
      (q "q1" { })
      (q "q2" { })
    ];
    nested.own = a: {
      q = a.leads (a.key 2);
      later = a.leads (a.key 3);
    };
    # unlike `q` in the two `p`, and a third after them, whose number waits: a third `p` could be the same as
    # both, so unlike values in two copies do not say that they are two
    nestedUnlike.f = p: [
      (p (inc [ (q "q1" { }) ]))
      (p (inc [ (q "q2" { }) ]))
      (q "q3" { })
    ];
    # two numbers that `==` joins
    nestedEqual.f = p: [
      (p (inc [ (holding 1) ]))
      (p (inc [ (holding 1.0) ]))
      (q "q2" { })
    ];
    # each `p` starts with a value that cannot be compared; then one lists one aspect and the second another
    listsUnlike.f =
      p:
      let
        first = _: p { name = "u"; };
      in
      [
        (perUser [
          (p (inc [
            (first 0)
            "whose"
          ]))
          (p (inc [
            (first 1)
            "only"
          ]))
        ])
      ];
    listsUnlike.own = a: {
      only = a.id "only";
      second = a.numbered (a.nth 1 (a.key 1));
    };
    # a member that nothing decides
    lateMember = {
      f = p: [
        (p { })
        (p (inc [ "w" ]))
        (p (inc [ "w" ]))
      ];
      members = [ "late" ];
    };
    # an unlike value whose second copy includes a guard that nothing decides
    lateInSecond.f = p: [
      (p { })
      (p { })
      (named "n" "n1" { })
      (named "n" "n2" (inc [
        "late"
        "w"
      ]))
    ];
    lateInSecond.own = a: {
      n = map (n: a.numbered (a.key n)) [
        2
        3
      ];
    };
    # a `q` with a part, below a cut at each user and in the two `p`: where it stands waits for them
    cutBeside.f =
      p:
      let
        held = q "q1" (inc [
          "w"
          "x0"
        ]);
      in
      [
        (p (inc [ held ]))
        (p (inc [ held ]))
        ({ user, ... }: cut [ "x0" ] // inc [ held ])
      ];
    # each user's part, in the order of the users, whichever copy is kept
    partsOrder.f = p: [
      (p { })
      (p { })
      (perUser [
        (s (inc [ "whose" ]))
        (s (inc [ "whose" ]))
      ])
    ];
    partsOrder.own = a: { s = a.leads (a.nth 0 (a.key 2)); };
    # one derivation by its output path, so the second repeats the first, and it alone includes `only`
    repeatHoldsOnly.f = p: [
      (p { })
      (p { })
      (derived [ ])
      (derived [ "only" ])
      (named "n" "n1" { })
      (named "n" "n2" (inc [ "w" ]))
    ];
    # `a` cuts `only`, so it hangs on the second `p` and on the second `s`; the two `s` can be compared
    askOrder =
      let
        # built anew for each aspect, since one value is the same as itself unread
        write =
          p: _:
          inc [
            (p (inc [
              "w"
              "only"
            ]))
            (s (inc [
              "w"
              "only"
            ]))
          ];
      in
      {
        f = _: [ ];
        defs = p: {
          a = write p 0 // cut [ "only" ];
          b = write p 1;
        };
        top = [
          "a"
          "b"
        ];
        own = a: { only = a.id "only"; };
      };
    # `q` first and last, and one in the second `p` that the first writes at another place: the number of the
    # last waits for the comparison. `r` stands beside, twice and unlike.
    laterNumber.f = p: around (p (inc [ elsewhere ])) (p (inc [ (q "q1" { }) ]));
    laterNumber.own = a: {
      first = a.numbered (a.key 0);
      beside = map (n: a.numbered (a.key n)) [
        4
        5
      ];
    };
    # the same list from its end: the `p` that holds this `q` is the first
    laterReversed.f = p: F.rev (programs.laterNumber.f p);
    laterReversed.own = a: {
      q = map (n: a.numbered (a.key n)) [
        2
        5
      ];
      beside = map (n: a.numbered (a.key n)) [
        0
        1
      ];
    };
    # the ways out that the refusal names
    laterTwoNames.f = p: around (p (inc [ elsewhere ])) (p (inc [ (q "q1" { }) ] // { name = "p2"; }));
    laterTwoNames.own = a: { q = a.numbered (a.key 3); };
    laterBoundOnce.f =
      p:
      let
        one = p (inc [ (q "q1" { }) ]);
      in
      around one one;
    laterBoundOnce.own = a: {
      q = a.numbered (a.key 3);
      p = a.numbered (a.key 2);
    };
    # a `q` written at a place of its own in each `p`, so each is alone under its name
    nestedApart.f = p: [
      (p (inc [ ({ name = "q"; } // m "q1") ]))
      (p (inc [ ({ name = "q"; } // m "q1") ]))
    ];
    nestedApart.own = a: { q = a.leads (a.nth 0 (a.key 0)); };
    inOne.f = p: [
      (p (inc [ "y" ]))
      (p (inc [
        (q "q1" { })
        "y"
      ]))
      (q "q1" { })
    ];
    inOne.own = a: {
      q = a.leads (a.key 2);
      second = a.leads (a.key 1);
    };
    heldByARepeat = {
      f = p: [
        (p { })
        (p { })
      ];
      defs = _: {
        a = inc [ guarded ];
        b = inc [ guarded ];
      };
      top = [
        "a"
        "b"
      ];
    };
    heldByARepeat.own = a: { held = a.instances "in"; };
    undecided = {
      f = p: [
        (p { })
        (p { })
      ];
      top = [ "late" ];
    };
    # two functions nobody supplies, under two parents
    twoParts.f = p: [
      (p { })
      (p { })
      (inc [ ({ absent, ... }: m "v1") ])
      (inc [ ({ absent, ... }: m "v2") ])
    ];
  };

  program =
    name: leaf:
    let
      it = programs.${name};
      unread = what: if leaf == "readable" then 1 else abort "gen-delivery test: ${what}";
      p =
        extra:
        named "p" "p" (removeAttrs extra [ "early" ])
        // {
          T = {
            marks = [ "p" ];
            call = shared;
            leaf = [ (unread "the leaf was compared") ];
          }
          // (if extra ? early then { before = [ (unread "the digest was read") ]; } else { });
        };
    in
    F.run {
      scopes = {
        h = [
          "top"
          "z"
        ]
        ++ it.members or [ ];
        k = [ "z" ];
      };
      fns = {
        f = { host, ... }: m "f" // inc (it.f p);
        whose = { user, ... }: m user;
      };
      defs = [
        (
          (it.defs or (_: { })) p
          // {
            top =
              inc (
                (it.top or [ ])
                ++ [
                  "f"
                  "y"
                ]
              )
              // cut (it.cuts or [ ]);
            y = m "y" // inc [ "x0" ];
            x0 = m "x0";
            z = m "z" // inc [ "zz" ];
            zz = m "zz";
            only = m "only";
            w = guard (pred.has "user") (m "w");
            late = guard (pred.has "absent") (m "late");
          }
        )
      ];
    };

  # The readings of host `h` that do not depend on how many `p` there are.
  answers =
    name: r:
    let
      g = r.projected.membershipGraph.h;
      other = r.projected.membershipGraph.k;
      inherit (r.instances.byNode.h) reaches vertices;
      asked = i: if i == null then null else marks (i.entry.T or null);
      text = k: asked (g.itemAt k);
      id = i: text (builtins.toJSON [ i ]);
      f = builtins.toJSON reaches.f;
      key = builtins.elemAt (g.itemAt f).successors;
      nth = n: k: builtins.elemAt (g.itemAt k).successors n;
      # `p`'s first copy
      p =
        {
          askOrder = nth 0 (builtins.toJSON [ "a" ]);
          listsUnlike = nth 0 (key 1);
          static = nth 0 (builtins.toJSON [ "a" ]);
          cutAboveOne = nth 0 (key 0);
          # number 0 is bob's: the instances are read in the order of their ids
          partsOfP = nth 0 (key 1);
          laterNumber = key 1;
          laterReversed = key 3;
          laterTwoNames = key 1;
          laterBoundOnce = key 1;
        }
        .${name} or (key 0);
      # what stands there, and which copy of its name it is
      numbered = k: "${text k} ${builtins.head (builtins.match ".*,([0-9]+)]" k)}";
      leads = k: "${text k}: ${F.words (map text (g.itemAt k).successors)}";
      stem = builtins.substring 0 (builtins.stringLength p - 2) p;
    in
    {
      other = {
        f = text f;
        p = text p;
        x0 = id "x0";
        y = id "y";
        z = id "z";
        zz = id "zz";
      };
      node = {
        roots = builtins.length g.roots;
        undecided = map (i: i.aspects) (builtins.attrValues g.undecided.items);
        otherHost = F.words (map asked (builtins.attrValues other.items));
      };
      first = leads p;
      nth = n: numbered (key n);
      own = (programs.${name}.own or (_: { })) {
        inherit
          id
          key
          leads
          nth
          numbered
          ;
        instances =
          mark:
          F.words (
            builtins.filter (t: t != null) (
              map id (
                builtins.filter (v: marks (vertices.${v}.entry.T or null) == mark) (builtins.attrNames vertices)
              )
            )
          );
      };
      # keys of no item: no key at all, a number no copy could have, a path no copy holds, more after the end
      none = builtins.filter (k: g.itemAt k != null) [
        ""
        "["
        "[\"@\""
        "[\"@\",\""
        "[\"@\",\"x\"]"
        "[\"@\",\"x\",0]"
        "[\"zz\",0]"
        "${stem}77]"
        "${stem}01]"
        "${stem}1,9]"
        "${stem}0,9]"
        "${stem}1]x"
        "${stem}]"
      ];
    };

  # The key of the last `q`, whose number waits for the two `p`.
  lastNumber =
    let
      r = program "laterNumber" "unreadable";
      g = r.projected.membershipGraph.h;
    in
    builtins.elemAt (g.itemAt (builtins.toJSON r.instances.byNode.h.reaches.f)).successors 3;

  # The keys for which `itemAt` and `items` differ, instances and keys of no item included. A second pending
  # function in one holder makes both ask the other readers, and the two are refused together.
  agree =
    r:
    let
      g = r.projected.membershipGraph.h;
      keys = builtins.attrNames g.items;
      asked =
        keys
        ++ map (v: builtins.toJSON [ v ]) (builtins.attrNames r.instances.byNode.h.vertices)
        ++ map (k: k + "x") keys;
      row =
        i:
        if i == null then
          null
        else
          {
            text = marks (i.entry.T or null);
            inherit (i) eid oid;
            # refused where one is undecided, in both
            successors = F.try i.successors;
          };
    in
    builtins.filter (k: F.try (row (g.itemAt k)) != F.try (row (g.items.${k} or null))) asked;
}
