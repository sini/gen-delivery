# UNDER A CUT, A COPY THAT REPEATS ANOTHER HAS THE PLACES IT IS WRITTEN AT, AND BRINGS WHAT IT LISTS THERE.
#
# Two derivations with one output path are equal to Nix, whatever else they hold, so one can stand inside the
# other and two can list unlike things. The node has the first. What that one leads to under a cut is what it
# lists itself, followed from its own place and from each repeat that lists it too. Every program is read by
# `membershipGraph` (`items` and `itemAt`), `occurrenceGraph`, `project` and `realize`, with every list as
# written and reversed. RED where a repeat's place is derived without asking what is written there: the first
# test then runs out of memory, and in the others a node leads to an aspect it does not have, or lacks one.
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
  derivation =
    name: includes:
    m name
    // inc includes
    // {
      inherit name;
      type = "derivation";
      outPath = "/${name}";
    };
  d = derivation "d";
  e = derivation "e";
  named = name: includes: m name // inc includes // { inherit name; };
  v = named "v";
  p = named "p";
  leaves = {
    x = m "x";
    y = m "y";
    z = m "z";
    w = guard (pred.has "user") (m "w");
  };

  # What host `h` has, one text where every reading agrees: the graphs are walked from their roots.
  read =
    r:
    let
      asked = r.projected.membershipGraph.h;
      built = r.projected.occurrenceGraph.h;
      walk =
        g: at:
        let
          keys = map (x: x.key) (
            builtins.genericClosure {
              startSet = map (key: { inherit key; }) g.roots;
              operator = x: map (key: { inherit key; }) (at x.key).successors;
            }
          );
          name = k: words (marksOf ((at k).entry.T or null));
          edges = builtins.concatMap (k: map (s: "${name k}>${name s}") (at k).successors) keys;
        in
        {
          has = words (sort (builtins.filter (n: n != "") (map name keys)));
          edges = sort edges;
        };
      itemAt = try (walk asked asked.itemAt);
      items = try (walk asked (k: asked.items.${k}));
      occurrences = try (walk built (k: built.items.${k}));
      project = words (try (sort (builtins.concatMap marksOf r.projected.nodes.h.classes.T)));
      realize = words (try (sort (r.realized.T.h or [ ])));
    in
    if
      itemAt == items && items == occurrences && items.has or null == project && project == realize
    then
      project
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
  both = F.inBoth read;
  # `a` lists `body` and cuts `x`; the host does, for all it has, or at the place `a`; or a function lists it and cuts
  cutBy = {
    aspect = body: o: {
      scopes.h = [ "a" ];
      defs = [
        leaves
        { a = cut [ "x" ] // inc (o (body o)); }
      ];
    };
    host = body: o: {
      scopes.h = [ "a" ];
      cuts.h = [ "x" ];
      defs = [
        leaves
        { a = inc (o (body o)); }
      ];
    };
    place = body: o: {
      scopes.h = [ "a" ];
      cuts.h.a = [ "x" ];
      defs = [
        leaves
        { a = inc (o (body o)); }
      ];
    };
    function = body: o: {
      scopes.h = [ "f" ];
      fns.f = { host, ... }: cut [ "x" ] // inc (o (body o));
      defs = [ leaves ];
    };
  };
  everyCut = body: builtins.mapAttrs (_: program: both (program body)) cutBy;
  same = answer: builtins.mapAttrs (_: _: answer) cutBy;
  # `first` below the cut and `second` in an aspect that cuts nothing: as named, `first` is what the host reads
  # first, and with the names changed it reads `second` first
  beside =
    first: second:
    let
      hosts = a: b: o: {
        scopes.h = o [
          "a"
          "b"
        ];
        defs = [
          leaves
          {
            a = a o;
            b = b o;
          }
        ];
      };
      cutting = o: cut [ "x" ] // inc (first o);
      open = o: inc (second o);
    in
    {
      cutFirst = both (hosts cutting open);
      cutLast = both (hosts open cutting);
    };
in
{
  flake.tests.a-cut-acts-where-a-copy-is-written = {
    test-a-repeat-inside-itself-ends = {
      expr = {
        two = everyCut (_: [ (d [ (d [ "x" ]) ]) ]);
        three = everyCut (_: [ (d [ (d [ (d [ "x" ]) ]) ]) ]);
        inline = everyCut (o: [
          (d (o [
            (inc [ (d [ "x" ]) ])
            "y"
          ]))
        ]);
        another = everyCut (_: [ (d [ (e [ (d [ (e [ "x" ]) ]) ]) ]) ]);
        value = everyCut (_: [ (d [ (v [ (d [ (v [ "x" ]) ]) ]) ]) ]);
      };
      expected = {
        two = same "d";
        three = same "d";
        inline = same "d y";
        another = same "d e";
        value = same "d v";
      };
    };
    # CONTROL for the one above and below: values that are no derivations hold the same where they are equal.
    test-equal-values-lead-on-from-each-place = {
      expr = {
        below = everyCut (o: [
          (v (o [
            "x"
            "y"
          ]))
          (p [
            (inc [
              (v (o [
                "x"
                "y"
              ]))
            ])
          ])
        ]);
        beside =
          beside
            (o: [
              (p [
                (v (o [
                  "x"
                  "y"
                ]))
              ])
            ])
            (o: [
              (v (o [
                "x"
                "y"
              ]))
            ]);
      };
      expected = {
        below = same "p v y";
        beside = {
          cutFirst = "p v x y";
          cutLast = "p v x y";
        };
      };
    };
    test-a-repeat-brings-only-what-it-lists = {
      expr = {
        nothing = beside (_: [ (d [ "x" ]) ]) (_: [ (d [ ]) ]);
        another = beside (_: [ (d [ "x" ]) ]) (_: [ (d [ "y" ]) ]);
        inline = beside (_: [ (d [ (inc [ "x" ]) ]) ]) (_: [ (d [ (inc [ "y" ]) ]) ]);
        value = beside (_: [ (d [ (v [ "x" ]) ]) ]) (_: [ (d [ (p [ ]) ]) ]);
        # CONTROL: it lists `x`, and nothing cuts that there
        same = beside (_: [ (d [ "x" ]) ]) (_: [ (d [ "x" ]) ]);
      };
      expected = {
        nothing = {
          cutFirst = "d";
          cutLast = "d";
        };
        another = {
          cutFirst = "d";
          cutLast = "d y";
        };
        inline = {
          cutFirst = "d";
          cutLast = "d y";
        };
        value = {
          cutFirst = "d v";
          cutLast = "d p";
        };
        same = {
          cutFirst = "d x";
          cutLast = "d x";
        };
      };
    };
    # The repeat has `z` before what both list, so the same include stands at another position in it.
    test-a-repeat-brings-what-it-lists-at-another-position = {
      expr = {
        direct = beside (_: [ (d [ "x" ]) ]) (o: [
          (d (o [
            "z"
            "x"
          ]))
        ]);
        inline = beside (_: [ (d [ (inc [ "x" ]) ]) ]) (o: [
          (d (o [
            "z"
            (inc [ "x" ])
          ]))
        ]);
        value = beside (_: [ (d [ (v [ "x" ]) ]) ]) (o: [
          (d (o [
            "z"
            (v [ "x" ])
          ]))
        ]);
      };
      expected = {
        direct = {
          cutFirst = "d x";
          cutLast = "d x z";
        };
        inline = {
          cutFirst = "d x";
          cutLast = "d x z";
        };
        value = {
          cutFirst = "d v x";
          cutLast = "d v x z";
        };
      };
    };
    # A `p` in a `d` that is dropped is dropped with it, and yet `p` is an item of the host: the one below the cut.
    # Where the dropped one stands nothing cuts `x`, so `x` is on the host by that way. RED
    # where the way is thrown away with the `d`, and, for the two users, where one user's part is.
    test-a-copy-dropped-with-another-still-opens-its-way = {
      expr =
        let
          program = held: o: {
            scopes.h = [ "f" ];
            fns.f =
              { host, ... }:
              inc (o [
                (cut [ "x" ] // inc [ (p [ "x" ]) ])
                held
              ]);
            defs = [ leaves ];
          };
        in
        {
          dropped = both (program (d [ (d [ (p [ "x" ]) ]) ]));
          # CONTROL: held by the first `d`, it is an item, and leads to `x`
          kept = both (program (d [ (p [ "x" ]) ]));
          # in a value of its own that only the second holds
          deeper = both (o: {
            scopes.h = [ "f" ];
            fns.f =
              { host, ... }:
              inc (o [
                (cut [ "x" ] // inc [ (v [ (p [ "x" ]) ]) ])
                (d [ (d [ (v [ (p [ "x" ]) ]) ]) ])
              ]);
            defs = [ leaves ];
          });
          # The first `d` holds a `p` as well, but another one. Reversed, the `d` that lists `x` is the first.
          other = both (o: {
            scopes.h = [ "f" ];
            fns.f =
              { host, ... }:
              inc (o [
                (cut [ "x" ] // inc [ (p [ "x" ]) ])
                (d [ (p [ ]) ])
                (d [ (p [ "x" ]) ])
              ]);
            defs = [ leaves ];
          });
          # the same across two aspects, whichever `d` is read first
          far = beside (
            o:
            o [
              (p [ "x" ])
              (d [ ])
            ]
          ) (_: [ (d [ (p [ "x" ]) ]) ]);
          # a part for each of two users, cut above the kept `p`
          users = both (o: {
            scopes.h = o [
              "a"
              "g"
            ];
            fns.g =
              { user, ... }:
              inc (o [
                (d [ ])
                (d [ (p [ "w" ]) ])
              ]);
            defs = [
              leaves
              { a = cut [ "w" ] // inc [ (p [ "w" ]) ]; }
            ];
          });
          # the dropped one is below the cut here: the kept one has its parts from its own place, and no reading asks for
          # those of the other, which the relation never walked
          beside = both (o: {
            scopes.h = o [
              "a"
              "f"
            ];
            fns.f =
              { host, ... }:
              cut [ "w" ]
              // inc (o [
                (d [ ])
                (d [ (named "m" [ "w" ]) ])
              ]);
            defs = [
              leaves
              { a = inc [ (named "m" [ "w" ]) ]; }
            ];
          });
          # a function's instance that only the second `d` leads to is no missing one
          instance = both (o: {
            scopes.h = o [
              "a"
              "b"
            ];
            defs = [
              leaves
              {
                a = cut [ "w" ] // inc [ (d [ "w" ]) ];
                b = inc [ (d [ (p [ "w" ]) ]) ];
              }
            ];
          });
        };
      expected = {
        dropped = "d p x";
        kept = "d p x";
        deeper = "d p v x";
        other = {
          written = "d p p x";
          reversed = "d p x";
        };
        instance = "d";
        far = {
          cutFirst = "d p x";
          cutLast = "d p x";
        };
        users = "d d p w w";
        beside = "d m w w";
      };
    };
    # Two `p` that list unlike things are two without a look at the rest, also where one is dropped with its `d`. RED
    # where they are compared to find the places of the first: the leaf fails, and nothing catches that.
    test-a-dropped-copy-that-lists-something-else-is-not-compared = {
      expr =
        let
          unread = includes: p includes // { T.marks = [ { }.leaf ]; };
          r = F.run {
            scopes.h = [ "f" ];
            fns.f =
              { host, ... }:
              inc [
                (d [
                  (d [
                    (unread [
                      "y"
                      "x"
                    ])
                  ])
                ])
                (
                  cut [ "x" ]
                  // inc [
                    (unread [
                      "x"
                      "z"
                    ])
                  ]
                )
              ];
            defs = [ leaves ];
          };
          g = r.projected.membershipGraph.h;
          keys = map (x: x.key) (
            builtins.genericClosure {
              startSet = map (key: { inherit key; }) g.roots;
              operator = x: map (key: { inherit key; }) (g.itemAt x.key).successors;
            }
          );
        in
        builtins.length keys;
      expected = 5;
    };
    # Two `v` hold a leaf that cannot be read, so nothing can say whether they are one. Each holds a `p` unlike the
    # first, which stands below a cut, so the first `p` waits for neither, and `z` beside it holds no `v` at all. RED
    # where the `v` are asked about before the `p`: the leaf fails, and nothing catches that.
    test-a-copy-below-a-cut-waits-for-its-own-name-alone = {
      expr =
        let
          of = mark: { name = "p"; } // m mark // inc [ "x" ];
          unread = includes: v includes // { T.marks = [ { }.leaf ]; };
          read =
            list:
            let
              g =
                (F.run {
                  scopes.h = [ "f" ];
                  fns.f = { host, ... }: inc list;
                  defs = [ leaves ];
                }).projected.membershipGraph.h;
              f = g.itemAt (builtins.head g.roots);
              name = k: words (marksOf ((g.itemAt k).entry.T or null));
              part = g.itemAt (builtins.head f.successors);
              first = builtins.head part.successors;
            in
            {
              p = name first;
              leads = map name (g.itemAt first).successors;
              z = name (builtins.elemAt f.successors 1);
            };
          program = around: [
            (cut [ "x" ] // inc [ (of "p0") ])
            "z"
            (around [ (of "p1") ])
            (around [ (of "p2") ])
          ];
        in
        {
          unread = read (program unread);
          # CONTROLS: `v` that can be read, and a first `p` that the second `v` holds too, uncut there
          read = read (program v);
          equal = read [
            (cut [ "x" ] // inc [ (of "p0") ])
            "z"
            (unread [ (of "p1") ])
            (unread [ (of "p0") ])
          ];
          # nothing is cut for the first `p`, nor where the one that cannot be read stands
          uncut = read [
            (inc [ (of "p0") ])
            "z"
            (cut [ "x" ] // inc [ (of "p1") ])
            (inc [ (of "p2" // { T.marks = [ { }.leaf ]; }) ])
          ];
        };
      expected = {
        unread = {
          p = "p0";
          leads = [ ];
          z = "z";
        };
        read = {
          p = "p0";
          leads = [ ];
          z = "z";
        };
        equal = {
          p = "p0";
          leads = [ "x" ];
          z = "z";
        };
        uncut = {
          p = "p0";
          leads = [ "x" ];
          z = "z";
        };
      };
    };
    # The second part of `v` cuts `x` itself, wherever `v` stands, so the include at its position is followed
    # nowhere, though the first part's is.
    test-an-include-is-followed-at-its-own-position = {
      expr =
        let
          value =
            o:
            v (o [
              (m "first" // inc [ "x" ])
              (m "second" // cut [ "x" ] // inc [ "x" ])
            ]);
          r = F.run {
            scopes.h = [
              "a"
              "b"
            ];
            defs = [
              leaves
              {
                a = cut [ "x" ] // inc [ (value (xs: xs)) ];
                b = inc [ (value (xs: xs)) ];
              }
            ];
          };
          edges =
            g:
            sort (
              builtins.concatMap (
                k:
                map (
                  s:
                  "${words (marksOf (g.items.${k}.entry.T or null))}>${
                    words (marksOf (g.items.${s}.entry.T or null))
                  }"
                ) g.items.${k}.successors
              ) (builtins.attrNames g.items)
            );
        in
        {
          asked = edges r.projected.membershipGraph.h;
          built = edges r.projected.occurrenceGraph.h;
        };
      expected = {
        asked = [
          ">v"
          ">v"
          "first>x"
          "v>first"
          "v>second"
        ];
        built = [
          ">v"
          ">v"
          "first>x"
          "v>first"
          "v>second"
        ];
      };
    };
    # A derivation that cuts for itself, a cut at a place inside one, and equal copies of two users with a part each.
    test-places-inside-and-parts = {
      expr = {
        inside = both (o: {
          scopes.h = [ "a" ];
          defs = [
            leaves
            {
              a = inc [
                (
                  d (o [
                    (d [ "x" ])
                    "y"
                  ])
                  // cut [ "x" ]
                )
              ];
            }
          ];
        });
        # the first `n` below a cut that stops nothing for the others: they keep the parts they had
        beside-another = both (o: {
          scopes.h = o [
            "a"
            "f"
            "g"
          ];
          fns = {
            f = { host, ... }: inc [ (v [ "w" ]) ];
            g =
              { user, ... }:
              inc [
                (v (o [
                  (v [ "w" ])
                  "w"
                ]))
              ];
          };
          defs = [
            leaves
            { a = cut [ "x" ] // inc [ (v [ "x" ]) ]; }
          ];
        });
        # the host cuts at the place of the second `d`
        place = both (o: {
          scopes.h = [ "a" ];
          cuts.h."a/includes/0/includes/0" = [ "x" ];
          defs = [
            leaves
            { a = inc [ (d [ (d (o [ "x" ])) ]) ]; }
          ];
        });
        parts = both (o: {
          scopes.h = [ "f" ];
          fns.f =
            { user, ... }:
            cut [ "x" ]
            // inc [
              (d (o [
                "w"
                (d (o [
                  "w"
                  "x"
                ]))
              ]))
              (v (o [
                "w"
                "x"
              ]))
            ];
          defs = [ leaves ];
        });
      };
      expected = {
        inside = "d y";
        place = "d";
        beside-another = "v v v w w";
        parts = "d d v w w";
      };
    };
  };
}
