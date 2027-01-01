# WHAT ONE OCCURRENCE LEADS TO (`membershipGraph.<node>.occurrenceAt`). `items` is content, once for all who include it,
# so its successors are those of any of them. Here the question is asked for one: does ann's way lead to what is bob's?
# Host `h` has the users ann and bob; a mark `x.ann` is content that says whose it is, so every answer says who.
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
  inherit (aspects) guard pred;
  inherit (F)
    cut
    inc
    m
    marksOf
    sort
    ;
  named =
    name: includes:
    m name
    // {
      inherit name includes;
    };
  package =
    name: includes:
    named name includes
    // {
      type = "derivation";
      outPath = "/${name}";
    };
  program =
    {
      tree,
      members ? [ "a" ],
      scope ? members,
      # further definitions, none of them a function
      more ? [ ],
    }:
    F.run {
      scopes.h = scope;
      defs = [ (removeAttrs tree (builtins.attrNames (fns tree))) ] ++ more;
      fns = fns tree;
    };
  fns =
    tree:
    builtins.listToAttrs (
      builtins.concatMap (
        name:
        if builtins.isFunction tree.${name} then
          [
            {
              inherit name;
              value = tree.${name};
            }
          ]
        else
          [ ]
      ) (builtins.attrNames tree)
    );
  # every pair `x>y` in which an occurrence of the content `x` leads, over any number of steps, to the content `y`
  reachOf =
    graph: stepsOf:
    let
      nameOf =
        key: builtins.concatStringsSep "," (marksOf ((graph.itemAt (stepsOf key).item).entry.T or null));
      from =
        keys:
        map (x: x.key) (
          builtins.genericClosure {
            startSet = map (key: { inherit key; }) keys;
            operator = x: map (key: { inherit key; }) (stepsOf x.key).successors;
          }
        );
    in
    sort (
      builtins.attrNames (
        builtins.listToAttrs (
          builtins.concatMap (
            key:
            map (to: {
              name = "${nameOf key}>${nameOf to}";
              value = null;
            }) (from (stepsOf key).successors)
          ) (from graph.roots)
        )
      )
    );
  graphOf = p: (program p).projected.membershipGraph.h;
  byOccurrence =
    p:
    let
      g = graphOf p;
    in
    reachOf g g.occurrenceAt;
  byInstance =
    p:
    let
      g = graphOf p;
    in
    reachOf g (item: {
      inherit item;
      inherit (g.itemAt item) successors;
    });
  concatMarks = builtins.concatMap marksOf;
  # the lines of a body with functions at two places, as delivered
  linesOf =
    order:
    let
      r = program {
        members = [ "b" ];
        tree.b =
          { host, ... }:
          inc [
            (m "A" // inc [ ({ user, ... }: m "P.${user}") ])
            (m "B" // inc [ ({ user, ... }: m "Q.${user}") ])
          ];
      };
    in
    (r.projectWith {
      inherit order;
      inherit (r) instances;
    }).nodes.h.classes.T;
  # of a program, what it says of the pairs asked for
  says = pairs: reach: map (p: builtins.elem p reach) pairs;
  crossed = [
    "a.ann>l.bob"
    "a.ann>l.ann"
    "a.bob>l.bob"
  ];
  a = { user, ... }: m "a.${user}" // inc [ "kit" ];
  l = { user, ... }: m "l.${user}";
  ways = {
    host = {
      kit = { host, ... }: m "kit" // inc [ "l" ];
    };
    plain = {
      kit = m "kit" // inc [ "l" ];
    };
    deep = {
      kit = { }: inc [ "k2" ];
      k2 = { }: inc [ "k3" ];
      k3 = { }: inc [ "l" ];
    };
    between = {
      kit = inc [ "k2" ];
      k2 = { host, ... }: inc [ "l" ];
    };
    written = {
      kit = { host, ... }: m "kit" // inc [ l ];
    };
  };
in
{
  flake.tests.for-whom-the-graph-answers = {
    # ann's way leads to ann's, and bob's to bob's. By instance, every way leads to both.
    test-one-way-leads-to-its-own = {
      expr = builtins.mapAttrs (
        _: way:
        let
          p.tree = {
            inherit a l;
          }
          // way;
        in
        {
          occurrence = says crossed (byOccurrence p);
          instance = says crossed (byInstance p);
        }
      ) ways;
      expected = builtins.mapAttrs (_: _: {
        occurrence = [
          false
          true
          true
        ];
        instance = [
          true
          true
          true
        ];
      }) ways;
    };
    # The same where the host lists `kit` too, and in ann's own graph.
    test-wherever-the-reader-stands = {
      expr = [
        (says crossed (byOccurrence {
          members = [
            "a"
            "kit"
          ];
          tree = {
            inherit a l;
          }
          // ways.host;
        }))
        (says crossed (byOccurrence {
          scope = {
            members = [ "a" ];
            user = true;
          };
          tree = {
            inherit a l;
          }
          // ways.host;
        }))
      ];
      expected = [
        [
          false
          true
          true
        ]
        [
          false
          true
          false
        ]
      ];
    };
    # Bob's way cuts `l`, and nobody else's.
    test-a-cut-is-of-the-way-it-stands-on = {
      expr =
        builtins.mapAttrs
          (
            _: way:
            says crossed (byOccurrence {
              tree = {
                a = { user, ... }: a { inherit user; } // (if user == "bob" then cut [ "l" ] else { });
                inherit l;
              }
              // way;
            })
          )
          {
            inherit (ways)
              host
              plain
              deep
              between
              ;
          };
      expected =
        builtins.mapAttrs
          (_: _: [
            false
            true
            false
          ])
          {
            host = null;
            plain = null;
            deep = null;
            between = null;
          };
    };
    # `c` cuts `a` and lists the plain `e`, which lists `a`: below `c`, `e` does not lead there.
    test-what-a-way-cut-in-a-plain-aspect = {
      expr =
        let
          reach = byOccurrence {
            members = [
              "a"
              "c"
            ];
            tree = {
              a = { user, ... }: m "a.${user}" // inc (if user == "ann" then [ "e" ] else [ ]);
              c = { host, ... }: m "c" // inc [ "e" ] // cut [ "a" ];
              e = m "e" // inc [ "a" ];
            };
          };
        in
        says [
          "c>e"
          "c>a.ann"
          "c>a.bob"
          "a.ann>a.ann"
        ] reach;
      expected = [
        true
        false
        false
        true
      ];
    };
    # Functions written at two places of one body: each place leads to its own.
    test-written-functions-stand-at-their-place = {
      expr =
        let
          reach = byOccurrence {
            members = [ "b" ];
            tree.b =
              { host, ... }:
              inc [
                (m "A" // inc [ ({ user, ... }: m "P.${user}") ])
                (m "B" // inc [ ({ user, ... }: m "Q.${user}") ])
              ];
          };
        in
        says [
          "A>P.ann"
          "A>Q.ann"
          "B>Q.ann"
          "B>P.ann"
        ] reach;
      expected = [
        true
        false
        true
        false
      ];
    };
    # Equal copies of a named value are one item. It leads, for each who wrote one, to what that copy leads to: its cuts
    # are read where it is written. RED where they are read at the delivered copy: `x.bob>y`.
    test-one-value-written-for-several = {
      expr =
        let
          y = m "y";
          v = named "v" [ "y" ];
          asks = says [
            "f.ann>y"
            "x.ann>y"
            "x.bob>y"
          ];
          within = user: xs: m "x.${user}" // inc [ v ] // cut xs;
          f = { user, ... }: m "f.${user}" // inc [ v ];
          g =
            { user, ... }:
            inc [
              (within user [ "y" ])
              "y"
            ];
        in
        [
          # one place, two users, one of whom cuts around it
          (asks (byOccurrence {
            tree = {
              inherit y;
              a =
                { user, ... }:
                inc [
                  (within user (if user == "bob" then [ "y" ] else [ ]))
                  "y"
                ];
            };
          }))
          # two aspects at other places, one of which cuts, in either order
          (asks (byOccurrence {
            members = [
              "f"
              "g"
            ];
            tree = { inherit f g y; };
          }))
          (asks (byOccurrence {
            members = [
              "f"
              "g"
            ];
            tree = {
              inherit y;
              f = g;
              g = f;
            };
          }))
        ];
      expected = [
        [
          false
          true
          false
        ]
        [
          true
          false
          false
        ]
        [
          true
          false
          false
        ]
      ];
    };
    # Two packages of one path are one item. What the second does not list, it does not lead to, though what stands
    # around it leads there. And an aspect that lists itself in a value written for several leads to itself for each.
    test-a-package-written-for-several = {
      expr = [
        (says
          [
            "in.first>x"
            "in.first>y"
            "in.second>x"
            "in.second>y"
            "second>x"
          ]
          (byOccurrence {
            members = [
              "first"
              "second"
            ];
            tree = {
              x = m "x";
              y = m "y";
              first =
                m "first"
                // inc [
                  (
                    m "in.first"
                    // inc [
                      (package "d" [
                        "x"
                        "y"
                      ])
                    ]
                  )
                ];
              second =
                m "second"
                // inc [
                  (m "in.second" // inc [ (package "d" [ "y" ]) ])
                  "x"
                ];
            };
          })
        )
        (says
          [
            "a.ann>a.ann"
            "a.bob>a.bob"
            "a.bob>a.ann"
          ]
          (byOccurrence {
            tree = {
              a = { user, ... }: m "a.${user}" // inc [ (named "v" [ "a" ] // cut [ "z" ]) ];
              z = m "z";
            };
          })
        )
      ];
      expected = [
        [
          true
          true
          false
          true
          true
        ]
        [
          true
          true
          false
        ]
      ];
    };
    # A second definition of `c` forces the list for ann. Her `a` leads to `c` and to nothing that stands in that list;
    # bob's does. RED where the row does not say that the list was lost: `a.ann>y`.
    test-a-list-forced-away-leads-nowhere = {
      expr =
        builtins.mapAttrs
          (
            _: y:
            says
              [
                "a.ann>c"
                "a.ann>y"
                "a.bob>y"
              ]
              (byOccurrence {
                tree = {
                  a = { user, ... }: m "a.${user}" // inc [ "c" ];
                  c = { host, ... }: m "c" // inc [ y ];
                  y = m "y";
                };
                more = [
                  { c = guard (pred.eq [ "user" ] "ann") (inc (genMerge.mkForce [ ])); }
                ];
              })
          )
          {
            plain = "y";
            inline = m "y";
            value = named "y" [ ];
          };
      expected =
        builtins.mapAttrs
          (_: _: [
            true
            false
            true
          ])
          {
            plain = null;
            inline = null;
            value = null;
          };
    };
    # A function in the list of the plain `kit`, for each user. Where the host's `b` includes `kit`, both functions are
    # there for it; where ann's `a` does, hers is.
    test-a-function-in-a-plain-list = {
      expr =
        let
          tree = {
            a = { user, ... }: m "a.${user}" // inc [ "kit" ];
            b = { host, ... }: m "b" // inc [ "kit" ];
            kit =
              m "kit"
              // inc [
                (guard (pred.eq [ "user" ] "ann") (m "w.ann"))
                (guard (pred.eq [ "user" ] "bob") (m "w.bob"))
              ];
          };
        in
        map
          (says [
            "kit>w.ann"
            "b>w.ann"
            "b>w.bob"
            "a.ann>w.ann"
            "a.ann>w.bob"
          ])
          [
            (byOccurrence {
              inherit tree;
              members = [ "b" ];
            })
            (byOccurrence {
              inherit tree;
              members = [
                "a"
                "b"
              ];
            })
          ];
      expected = [
        [
          true
          true
          true
          false
          false
        ]
        [
          true
          true
          true
          true
          false
        ]
      ];
    };
    # A key that is no root and no successor of one: no occurrence. No entry is opened by the question.
    test-what-is-no-key = {
      expr =
        let
          p.tree = {
            a = { user, ... }: inc [ "e" ];
            e.T = throw "the content was read";
          };
          g = graphOf p;
          root = builtins.head g.roots;
          e = builtins.head (g.itemAt root).successors;
        in
        {
          plain = g.occurrenceAt e;
          below = (g.occurrenceAt (builtins.head (g.occurrenceAt root).successors)).item == e;
        };
      expected = {
        plain = null;
        below = true;
      };
    };
    # THE FUNCTIONS WRITTEN IN ONE BODY, each at its place. A leads to P and B to Q, by instance as by occurrence, also
    # where the body names itself, and where each user has a copy of one named value that holds them. RED (all of them on
    # the first place that holds one): A leads to P and Q, and B to nothing.
    test-each-place-leads-to-what-is-written-there = {
      expr =
        let
          of = name: { user, ... }: m "${name}.${user}";
          places = [
            (m "A" // inc [ (of "P") ])
            (m "B" // inc [ (of "Q") ])
          ];
          pairs = p: {
            instance = byInstance p;
            occurrence = byOccurrence p;
          };
          own =
            p: builtins.mapAttrs (_: builtins.filter (x: builtins.match "[AB]>[PQ].*" x != null)) (pairs p);
        in
        {
          body = own {
            members = [ "b" ];
            tree.b = { host, ... }: inc places;
          };
          names-itself = own {
            members = [ "b" ];
            tree.b = { host, ... }: inc (places ++ [ (m "C" // inc [ "b" ]) ]);
          };
          a-copy-for-each = own {
            members = [ "b" ];
            tree.b =
              { user, ... }:
              inc [
                (named "box" [
                  (m "A" // inc [ ({ host, user, ... }: m "P.${user}") ])
                  (m "B" // inc [ ({ host, user, ... }: m "Q.${user}") ])
                ])
              ];
          };
        };
      expected =
        let
          both = x: {
            instance = x;
            occurrence = x;
          };
          each = [
            "A>P.ann"
            "A>P.bob"
            "B>Q.ann"
            "B>Q.bob"
          ];
        in
        {
          body = both each;
          names-itself = both each;
          a-copy-for-each = both each;
        };
    };
    # A piece that names the aspect it stands in leads to that aspect, in one step, and to no function written beside it.
    test-a-body-that-names-itself-leads-to-itself-alone = {
      expr =
        let
          g = graphOf {
            members = [ "b" ];
            tree.b =
              { host, ... }:
              m "b"
              // inc [
                (m "A" // inc [ ({ user, ... }: m "P.${user}") ])
                (m "C" // inc [ "b" ])
              ];
          };
          marksAt = key: marksOf ((g.itemAt key).entry.T or null);
          at = builtins.filter (key: marksAt key == [ "C" ]) (builtins.attrNames g.items);
          stepsOf = it: map marksAt it.successors;
        in
        {
          items = map (key: stepsOf g.items.${key}) at;
          itemAt = map (key: stepsOf (g.itemAt key)) at;
        };
      expected = {
        items = [ [ [ "b" ] ] ];
        itemAt = [ [ [ "b" ] ] ];
      };
    };
    # What is delivered does not read those places: the lines come in the order they always had.
    test-the-delivered-order-of-written-functions = {
      expr = map (order: builtins.concatMap marksOf (linesOf order)) [
        "shortlex"
        "preorder"
      ];
      expected = [
        [
          "A"
          "B"
          "P.ann"
          "P.bob"
          "Q.ann"
          "Q.bob"
        ]
        [
          "A"
          "P.ann"
          "P.bob"
          "Q.ann"
          "Q.bob"
          "B"
        ]
      ];
    };
    # A FUNCTION WRITTEN IN A PLAIN ASPECT'S LIST is for the user whose aspect includes that one, in both orders, and the
    # graph says so. Who the user is, is not read for it.
    test-a-function-in-a-plain-list-is-for-who-asked = {
      expr =
        let
          placed.r = { user, ... }: m "l.${user}";
          r = F.run {
            inherit placed;
            scopes.h = [ "a" ];
            defs = [
              {
                kit = inc [ "far" ];
                far = inc [ (doorOver placed).nodes.r ];
              }
            ];
            fns = { inherit a; };
          };
          g = r.projected.membershipGraph.h;
        in
        {
          lines =
            map
              (
                order:
                sort (
                  concatMarks
                    (r.projectWith {
                      inherit order;
                      inherit (r) instances;
                    }).nodes.h.classes.T
                )
              )
              [
                "shortlex"
                "preorder"
              ];
          says = says crossed (reachOf g g.occurrenceAt);
        };
      expected = {
        lines =
          let
            each = [
              "a.ann"
              "a.bob"
              "l.ann"
              "l.bob"
            ];
          in
          [
            each
            each
          ];
        says = [
          false
          true
          true
        ];
      };
    };
  };
}
