# A PART THAT A USER'S WAY BRINGS IS AT THAT USER, HOWEVER THE VALUE THAT HOLDS IT IS WRITTEN.
#
# `w` is a function of a user, so ann has `w.ann` and bob `w.bob`, and a missing part shows whose it is. The value
# that holds it stands several times on the host: in two users' functions, inside another value, in a package that
# another of its path drops, or in two aspects of which one cuts. The host has it once, and it leads to what each of
# them leads to. Every program is read by `membershipGraph` (`items` and `itemAt`), `occurrenceGraph`, `project` and
# `realize`, with every list as written and reversed. RED where the parts are looked for at the delivered value alone,
# or are taken for found where a dropped value holds them, or are named by where they are written.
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
    cut
    inc
    m
    marksOf
    sort
    try
    words
    ;
  inherit (aspects) guard pred;
  named = name: includes: m name // inc includes // { inherit name; };
  derivation =
    name: includes:
    named name includes
    // {
      type = "derivation";
      outPath = "/${name}";
    };
  d = derivation "d";
  n = named "n";
  p = named "p";
  v = named "v";
  leaves = {
    x = m "x";
    y = m "y";
    s = m "s" // inc [ "w" ];
    t = m "t" // inc [ "x" ];
    far = m "far" // inc [ "gx" ];
    gx = g [ "x" ];
    mine = guard (pred.eq [ "user" ] "ann") (m "mine");
  };
  w = { user, ... }: m "w.${user}";
  # a guard on the user, written where it stands
  g = includes: guard (pred.has "user") (m "u" // inc includes);

  walk =
    graph: at:
    let
      keys = map (x: x.key) (
        builtins.genericClosure {
          startSet = map (key: { inherit key; }) graph.roots;
          operator = x: map (key: { inherit key; }) (at x.key).successors;
        }
      );
      name = k: words (marksOf ((at k).entry.T or null));
    in
    {
      has = words (sort (builtins.filter (n: n != "") (map name keys)));
      edges = sort (
        builtins.concatMap (k: map (s: "${name k}>${name s}") (at k).successors) (
          builtins.filter (k: name k != "") keys
        )
      );
    };
  # What host `h` has, one text where every reading agrees, and what leads to what.
  readAll =
    r:
    let
      asked = r.projected.membershipGraph.h;
      built = r.projected.occurrenceGraph.h;
      itemAt = try (walk asked asked.itemAt);
      items = try (walk asked (k: asked.items.${k}));
      occurrences = try (walk built (k: built.items.${k}));
      project = words (try (sort (builtins.concatMap marksOf r.projected.nodes.h.classes.T)));
      realize = words (try (sort (r.realized.T.h or [ ])));
    in
    if
      itemAt == items && items == occurrences && items.has or items == project && project == realize
    then
      {
        has = project;
        edges = words (items.edges or [ ]);
      }
    else
      {
        inherit
          itemAt
          items
          occurrences
          project
          realize
          ;
      };
  both = F.inBoth (r: (x: x.has or x) (readAll r));
  edges = F.inBoth (r: (x: x.edges or x) (readAll r));
  # `shared` in an aspect, and `own user` in a function of a user
  forUsers = shared: own: o: {
    scopes.h = o [
      "c"
      "f"
    ];
    fns = {
      inherit w;
      f = { user, ... }: inc (o (own user));
    };
    defs = [
      leaves
      { c = inc (o shared); }
    ];
  };
  onlyFor =
    who: xs: user:
    if user == who then xs else [ ];
  # `first` in an aspect that cuts, `second` in one that cuts `others`
  twoCuts = targets: others: first: second: o: {
    scopes.h = o [
      "a"
      "b"
    ];
    fns = { inherit w; };
    defs = [
      leaves
      {
        a = cut targets // inc (o first);
        b = cut others // inc (o second);
      }
    ];
  };
  below = value: twoCuts [ "x" ] [ ] [ value ] [ value ];
in
{
  flake.tests.a-part-is-at-its-user = {
    # The second `d` is dropped, so what it holds does not say that bob's part is there.
    test-beside-two-packages-of-one-path = {
      expr =
        let
          program = forUsers [
            (d [ ])
            (d [ "w" ])
          ];
        in
        {
          has = both (program (_: [ (v [ "w" ]) ]));
          # `v` leads to both also where, reversed, the `d` that the host has leads to them as well
          edges = edges (program (_: [ (v [ "w" ]) ]));
          inside = both (
            forUsers [ ] (_: [
              (v [ "w" ])
              (d [ (d [ "w" ]) ])
            ])
          );
          # CONTROL: nothing in the second `d`
          empty = both (
            forUsers [
              (d [ ])
              (d [ ])
            ] (_: [ (v [ "w" ]) ])
          );
        };
      expected = {
        has = "d v w.ann w.bob";
        edges = {
          written = "v>w.ann v>w.bob";
          reversed = "d>w.ann d>w.bob v>w.ann v>w.bob";
        };
        inside = "d d v w.ann w.bob";
        empty = "d v w.ann w.bob";
      };
    };
    # Inline content in the second `n` is delivered under the number of that `n`.
    test-in-inline-content-of-a-nested-later-copy = {
      expr = {
        two = both (
          forUsers [ ] (_: [
            (n [ ])
            (v [ (n [ (inc [ "w" ]) ]) ])
          ])
        );
        three = both (
          forUsers [ ] (_: [
            (n [ ])
            (p [ (v [ (n [ (inc [ (inc [ "w" ]) ]) ]) ]) ])
          ])
        );
        # CONTROL: written in the `n` itself
        direct = both (
          forUsers [ ] (_: [
            (n [ ])
            (v [ (n [ "w" ]) ])
          ])
        );
      };
      expected = {
        two = "n n v w.ann w.bob";
        three = "n n p v w.ann w.bob";
        direct = "n n v w.ann w.bob";
      };
    };
    # The host has ann's `n`. Bob's stands only in a value that is dropped, and his part is his all the same.
    test-in-a-copy-dropped-with-another = {
      expr = {
        value = both (forUsers [ ] (user: onlyFor "ann" [ (n [ "w" ]) ] user ++ [ (v [ (n [ "w" ]) ]) ]));
        package = both (
          forUsers [ ] (
            user:
            onlyFor "ann" [ (n [ "w" ]) ] user
            ++ [
              (d [ ])
              (d [ (n [ "w" ]) ])
            ]
          )
        );
        static = both (
          forUsers [
            (d [ ])
            (d [ (n [ "w" ]) ])
          ] (onlyFor "ann" [ (n [ "w" ]) ])
        );
        # CONTROLS: bob has none, and says so
        annOnly = both (forUsers [ ] (onlyFor "ann" [ (n [ "w" ]) ]));
        bobOnly = both (forUsers [ ] (onlyFor "bob" [ (v [ (n [ "w" ]) ]) ]));
      };
      expected = {
        value = "n v w.ann w.bob";
        package = "d d n w.ann w.bob";
        static = "d n w.ann w.bob";
        annOnly = "n w.ann";
        bobOnly = "n v w.bob";
      };
    };
    # A guard written in the value is one guard for each place, by name. `a` cuts `x`, and by way of `b` it is there.
    test-behind-a-guard-written-in-a-repeated-value = {
      expr = {
        direct = both (
          below (v [
            (g [
              "w"
              "x"
            ])
          ])
        );
        # the first `v` that is read is the one nothing cuts
        cutLast = both (twoCuts [ ] [ "x" ] [ (v [ (g [ "x" ]) ]) ] [ (v [ (g [ "x" ]) ]) ]);
        inline = both (
          below (v [
            (inc [
              (g [
                (inc [
                  "w"
                  "x"
                ])
              ])
            ])
          ])
        );
        nested = both (
          below (p [
            (n [
              (v [
                (g [
                  "w"
                  "x"
                ])
              ])
            ])
          ])
        );
        package = both (below (d [ (g [ "x" ]) ]));
        named = both (below (v [ (g [ (p [ "x" ]) ]) ]));
        # each cuts what the other leads to
        each = both (
          twoCuts [ "x" ] [ "w" ]
            [
              (v [
                (g [
                  "w"
                  "x"
                ])
              ])
            ]
            [
              (v [
                (g [
                  "w"
                  "x"
                ])
              ])
            ]
        );
        # the other package has it behind other things, another guard among them
        moved = both (
          twoCuts [ "x" ] [ ]
            [ (d [ (g [ "x" ]) ]) ]
            [
              (d [
                "y"
                (g [ "y" ])
                (g [ "x" ])
              ])
            ]
        );
        # and has it twice, once below a cut of its own: nothing cuts `x` behind the other, so the host has it, and the
        # one guard that the host has leads there, as for an include that is listed twice
        twice = both (
          twoCuts [ "x" ] [ ]
            [ (d [ (inc [ (g [ "x" ]) ]) ]) ]
            [
              (d [
                (cut [ "x" ] // inc [ (g [ "x" ]) ])
                (g [ "x" ])
              ])
            ]
        );
        # CONTROL: another value of that name has a guard of its own, and it alone leads on
        unlike = edges (twoCuts [ "x" ] [ ] [ (v [ (g [ "x" ]) ]) ] [ (v [ (g [ "x" ]) ] // m "other") ]);
        # CONTROLS: both cut it; another guard at that place, which a package does not tell apart
        cutTwice = both (twoCuts [ "x" ] [ "x" ] [ (v [ (g [ "x" ]) ]) ] [ (v [ (g [ "x" ]) ]) ]);
        another = both (
          twoCuts [ "x" ] [ ]
            [ (d [ (g [ "x" ]) ]) ]
            [
              (d [
                (g [
                  "x"
                  "y"
                ])
              ])
            ]
        );
      };
      expected = {
        direct = "u u v w.ann w.bob x";
        cutLast = "u u v x";
        inline = "u u v w.ann w.bob x";
        nested = "n p u u v w.ann w.bob x";
        package = "d u u x";
        named = "p u u v x";
        moved = "d u u x";
        twice = "d u u x";
        unlike = "other>u other>u u>x u>x v>u v>u";
        each = "u u v w.ann w.bob x";
        cutTwice = "u u v";
        another = "d u u";
      };
    };
    # Guards of an equal package that include the same and say otherwise something else. They open the same for the same
    # user, so they are not told apart, and what they say is not read: nor is the condition, which held where there is an
    # instance. RED where the text decides: the host then lacks what the way by `b` brings.
    test-guards-that-include-the-same-open-the-same = {
      expr =
        let
          other = condition: includes: guard condition (m "other" // inc includes);
          beside =
            targets: first: second:
            both (twoCuts targets [ ] [ (d first) ] [ (d ([ "y" ] ++ second)) ]);
          any = pred.has "user";
          # bound once; a leaf of its text cannot be read
          unread = guard any (
            m "u"
            // inc [ "w" ]
            // {
              T.marks = [ "u" ];
              T.leaf = { }.leaf;
            }
          );
          graph =
            (F.run (
              twoCuts [ "w" ] [ ]
                [ (d [ unread ]) ]
                [
                  (d [
                    "y"
                    unread
                  ])
                ]
                (xs: xs)
            )).projected.membershipGraph.h;
          next = builtins.concatMap (k: (graph.itemAt k).successors);
        in
        {
          aspect = beside [ "x" ] [ (g [ "x" ]) ] [ (other any [ "x" ]) ];
          # each user's guard opens the way to that user's part
          parts = beside [ "w" ] [ (g [ "w" ]) ] [ (other any [ "w" ]) ];
          annOnly = beside [ "w" ] [ (g [ "w" ]) ] [ (other (pred.eq [ "user" ] "ann") [ "w" ]) ];
          bobOnly = beside [ "w" ] [ (g [ "w" ]) ] [ (other (pred.eq [ "user" ] "bob") [ "w" ]) ];
          # two that include the same, one of them cut for its user, by the aspect or by what it says itself
          oneCut =
            beside [ "w" ]
              [ (g [ "w" ]) ]
              [
                (cut [ "w" ] // inc [ (g [ "w" ]) ])
                (other any [ "w" ])
              ];
          ownCut =
            beside [ "w" ]
              [ (g [ "w" ]) ]
              [
                (guard any (m "u" // cut [ "w" ] // inc [ "w" ]))
                (other any [ "w" ])
              ];
          # one for ann is cut, and the one for bob is not
          annCut =
            beside [ "w" ]
              [ (g [ "w" ]) ]
              [
                (cut [ "w" ] // inc [ (other (pred.eq [ "user" ] "ann") [ "w" ]) ])
                (other (pred.eq [ "user" ] "bob") [ "w" ])
              ];
          unreadable = sort (
            map (k: words (marksOf (graph.itemAt k).entry.T)) (
              next (next (next [ (builtins.head graph.roots) ]))
            )
          );
          # CONTROLS: every one is cut; one that includes more is another guard
          allCut =
            beside [ "w" ]
              [ (g [ "w" ]) ]
              [
                (
                  cut [ "w" ]
                  // inc [
                    (g [ "w" ])
                    (other any [ "w" ])
                  ]
                )
              ];
          more =
            beside [ "x" ]
              [ (g [ "x" ]) ]
              [
                (g [
                  "x"
                  "y"
                ])
              ];
        };
      expected = {
        aspect = "d u u x";
        parts = "d u u w.ann w.bob";
        annOnly = "d u u w.ann";
        bobOnly = "d u u w.bob";
        oneCut = "d u u w.ann w.bob";
        ownCut = "d u u w.ann w.bob";
        annCut = "d u u w.bob";
        unreadable = [
          "w.ann"
          "w.bob"
        ];
        allCut = "d u u";
        more = "d u u";
      };
    };
    # The relation applies no guard written in a function's body. Where the host has the same value from an aspect, what
    # that one leads to is the answer, unless a cut there leaves open whether the other leads on.
    test-a-guard-in-a-function-beside-the-same-in-an-aspect = {
      expr =
        let
          program = targets: value: o: {
            scopes.h = o [
              "a"
              "f"
            ];
            fns = {
              inherit w;
              f = { user, ... }: inc [ value ];
            };
            defs = [
              leaves
              { a = cut targets // inc [ value ]; }
            ];
          };
        in
        {
          open = both (program [ ] (v [ (g [ "x" ]) ]));
          elsewhere = both (program [ "y" ] (v [ (g [ "x" ]) ]));
          # cut beside the guard, and not behind it
          beside = both (
            program [ "x" ] (v [
              (g [ "w" ])
              "x"
            ])
          );
          cut = both (program [ "x" ] (v [ (g [ "x" ]) ]));
        };
      expected = {
        open = "u u v x";
        elsewhere = "u u v x";
        beside = "u u v w.ann w.bob x";
        cut = "REFUSED";
      };
    };
    # The cut stands further behind the guard: at an aspect it leads to, in a value of its body, or where only one
    # user's way is stopped. RED where it is looked for at the guard itself: the readings then answer without what the
    # function's way brings. `s` leads to each user's own `w`, `t` to `x`.
    test-what-is-cut-further-behind-such-a-guard = {
      expr =
        let
          holding = includes: v [ (g includes) ];
          program = value: own: more: o: {
            scopes.h =
              o [
                "a"
                "f"
              ]
              ++ builtins.attrNames (removeAttrs more [ "k" ])
              ++ (if more ? k then [ "k" ] else [ ]);
            fns = {
              inherit w;
              f = { user, ... }: inc (o (own user));
              k = { user, ... }: inc (o ((more.k or (_: [ ])) user));
            };
            defs = [
              leaves
              (
                {
                  a =
                    cut [
                      "w"
                      "x"
                    ]
                    // inc [ value ];
                }
                // removeAttrs more [ "k" ]
              )
            ];
          };
          everyone = value: both (program value (_: [ value ]) { });
        in
        {
          aspect = everyone (holding [ "t" ]);
          value = everyone (holding [ (p [ "x" ]) ]);
          two = everyone (holding [ (p [ (inc [ "t" ]) ]) ]);
          guard = everyone (holding [ "far" ]);
          aspectUser = everyone (holding [ "s" ]);
          aspectAnn = both (program (holding [ "s" ]) (onlyFor "ann" [ (holding [ "s" ]) ]) { });
          # ann reaches `s` by a way of her own, so nothing is cut at it: bob's part is still in doubt
          other = both (
            program (holding [ "s" ]) (onlyFor "bob" [ (holding [ "s" ]) ]) { k = onlyFor "ann" [ "s" ]; }
          );
          # CONTROLS: an aspect that cuts nothing has the value too, so its guard says what there is; and a cut that is
          # not behind the guard leaves no doubt
          opened = both (
            program (holding [ (p [ "x" ]) ]) (_: [ (holding [ (p [ "x" ]) ]) ]) {
              b = inc [ (holding [ (p [ "x" ]) ]) ];
            }
          );
          declined = everyone (holding [ "mine" ]);
          beside = both (
            program (holding [ "y" ]) (_: [ (holding [ "y" ]) ]) { b = cut [ "x" ] // inc [ "t" ]; }
          );
        };
      expected = {
        aspect = "REFUSED";
        value = "REFUSED";
        two = "REFUSED";
        guard = "REFUSED";
        aspectUser = "REFUSED";
        aspectAnn = "REFUSED";
        other = "REFUSED";
        opened = "p u u v x";
        declined = "mine u u v";
        beside = "t u u v y";
      };
    };
    # A reader that takes the items as a set, and follows no successor, is refused too. So is one of a guard that only a
    # dropped package holds, in a function: no copy of an aspect answers for it. `undecided` names nothing where the
    # answer is whole.
    test-the-items-as-a-set-say-all-or-refuse = {
      expr =
        let
          value = includes: v [ (g includes) ];
          all =
            graph:
            words (
              try (
                sort (
                  builtins.concatMap (k: marksOf (graph.items.${k}.entry.T or null)) (builtins.attrNames graph.items)
                )
              )
            );
          program =
            others: own:
            let
              r = F.run {
                scopes.h = builtins.attrNames others ++ [ "f" ];
                fns.f = { user, ... }: inc own;
                defs = [
                  leaves
                  others
                ];
              };
            in
            {
              asked = all r.projected.membershipGraph.h;
              built = all r.projected.occurrenceGraph.h;
              undecided = try (builtins.attrNames r.projected.membershipGraph.h.undecided.items);
            };
          cutting = includes: cut [ "x" ] // inc [ (value includes) ];
          sets = p: { inherit (p) asked built; };
        in
        {
          behind = sets (program { a = cutting [ "t" ]; } [ (value [ "t" ]) ]);
          dropped = sets (
            program { } [
              (d [ ])
              (d [ (value [ "x" ]) ])
            ]
          );
          # the second `e` is dropped with a guard that an aspect writes, and that the relation did not apply there either
          aspect =
            let
              e = derivation "e";
            in
            sets (program { a = inc [ (e [ (e [ (d [ (g [ "x" ]) ]) ]) ]) ]; } [ ]);
          # each of the two cuts what the other leads to
          opened =
            program
              {
                a = cutting [
                  "x"
                  "y"
                ];
                b =
                  cut [ "y" ]
                  // inc [
                    (value [
                      "x"
                      "y"
                    ])
                  ];
              }
              [
                (value [
                  "x"
                  "y"
                ])
              ];
        };
      expected = {
        behind = {
          asked = "REFUSED";
          built = "REFUSED";
        };
        dropped = {
          asked = "REFUSED";
          built = "REFUSED";
        };
        aspect = {
          asked = "REFUSED";
          built = "REFUSED";
        };
        opened = {
          asked = "u u v x y";
          built = "u u v x y";
          undecided = [ ];
        };
      };
    };
    # What the refusal says to write instead: the guard declared, and named in the value. Every answer comes back.
    test-the-guard-declared-answers = {
      expr =
        let
          program = own: cuts: brought: o: {
            scopes.h = o [
              "a"
              "f"
            ];
            cuts.h = cuts;
            fns.f = { host, ... }: brought // inc [ (v [ "ux" ]) ];
            defs = [
              leaves
              {
                ux = g [ "x" ];
                a = own // inc [ (v [ "ux" ]) ];
              }
            ];
          };
          cx = cut [ "x" ];
        in
        {
          one = both (program cx [ ] { });
          both = both (program cx [ ] cx);
          host = both (program { } [ "x" ] { });
        };
      expected = {
        one = "u u v x";
        both = "u u v";
        host = "u u v";
      };
    };
    # The guard's own text names no user, its parts do: ann's guard leads to ann's part alone. RED where a guard is given
    # the instances that the same guard has for the other user.
    test-each-users-guard-leads-to-its-own = {
      expr =
        let
          r = F.run (twoCuts [ "w" ] [ ] [ (v [ (g [ "w" ]) ]) ] [ (v [ (g [ "w" ]) ]) ] (xs: xs));
          leads =
            graph: at:
            let
              next = builtins.concatMap (k: (at k).successors);
              guards = builtins.attrNames (
                builtins.listToAttrs (
                  map (name: {
                    inherit name;
                    value = null;
                  }) (next (next graph.roots))
                )
              );
              name = k: words (marksOf (at k).entry.T);
            in
            sort (map (k: words (map name (at k).successors)) guards);
          asked = r.projected.membershipGraph.h;
          built = r.projected.occurrenceGraph.h;
        in
        {
          asked = leads asked asked.itemAt;
          built = leads built (k: built.items.${k});
        };
      expected = {
        asked = [
          "w.ann"
          "w.bob"
        ];
        built = [
          "w.ann"
          "w.bob"
        ];
      };
    };
    # Bob's function alone writes the value there, so what ann's guard leads to is not in doubt.
    test-only-the-user-in-doubt-is-refused = {
      expr =
        let
          asked =
            (F.run {
              scopes.h = [
                "a"
                "f"
              ];
              fns = {
                inherit w;
                f =
                  { user, ... }:
                  inc (
                    onlyFor "bob" [
                      (v [
                        (g [
                          "w"
                          "x"
                        ])
                      ])
                    ] user
                  );
              };
              defs = [
                leaves
                {
                  a =
                    cut [ "x" ]
                    // inc [
                      (v [
                        (g [
                          "w"
                          "x"
                        ])
                      ])
                    ];
                }
              ];
            }).projected.membershipGraph.h;
          inherit (asked) itemAt;
          holder = builtins.head (itemAt (builtins.head asked.roots)).successors;
        in
        map (k: try (map (s: words (marksOf (itemAt s).entry.T)) (itemAt k).successors))
          (itemAt holder).successors;
      expected = [
        [ "w.ann" ]
        "REFUSED"
      ];
    };
    # Nothing decides the guard for bob, and the host has ann's `v`. That it is not decided is said, never left out.
    test-a-part-nothing-decides-for-one-user-is-refused = {
      expr =
        let
          program = condition: o: {
            scopes.h = [ "f" ];
            fns.f = { user, ... }: inc [ (v [ "late" ]) ];
            defs = [
              leaves
              { late = guard condition (m "late"); }
            ];
          };
          ann = pred.eq [ "user" ] "ann";
          read = F.inBoth (r: words (try (sort (builtins.concatMap marksOf r.projected.nodes.h.classes.T))));
        in
        {
          open = read (
            program (
              pred.any [
                ann
                (pred.has "absent")
              ]
            )
          );
          # CONTROL: decided, and false for bob
          off = read (program ann);
        };
      expected = {
        open = "REFUSED";
        off = "late v";
      };
    };
    # What a dropped package holds is accounted for, also through a value in a guard's body and an aspect with a part.
    test-what-a-dropped-package-holds-is-no-missing-one = {
      expr = both (twoCuts [ ] [ ] [ (d [ ]) ] [ (d [ (g [ (n [ "s" ]) ]) ]) ]);
      expected = "d";
    };
    # A question about `v` compares no other name: the two `p` hold what cannot be read, and one of them holds a `w`.
    # RED where it is decided by them whether bob's part is found elsewhere.
    test-a-question-about-the-holder-asks-of-no-other-name = {
      expr =
        let
          unreadable =
            includes:
            inc includes
            // {
              name = "p";
              T.marks = [ { }.leaf ];
            };
          asked =
            (F.run (
              forUsers [
                (unreadable [ (inc [ ]) ])
                (unreadable [ (inc [ "w" ]) ])
              ] (_: [ (v [ "w" ]) ]) (xs: xs)
            )).projected.membershipGraph.h;
          inherit (asked) itemAt;
          name = k: words (marksOf (itemAt k).entry.T);
          ofUsers = builtins.tail asked.roots;
        in
        map (
          f:
          map (k: {
            name = name k;
            leadsTo = map name (itemAt k).successors;
          }) (itemAt f).successors
        ) ofUsers;
      expected =
        let
          one = {
            name = "v";
            leadsTo = [
              "w.ann"
              "w.bob"
            ];
          };
        in
        [
          [ one ]
          [ one ]
        ];
    };
  };
}
