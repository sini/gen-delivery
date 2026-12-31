# WHAT AN ASPECT CUTS IS NOT VISITED BELOW IT, AND ANOTHER ROUTE STILL BRINGS IT.
#
# `without` is declared a cut here (`keySemantics.without.category = "cut"`), so `a = { without = [ "x" ]; }`
# says: below `a`, `x` is not visited. gen-aspects' walk decides that by the way to each place, and says in
# the relation what it stopped; gen-delivery reads it and applies nothing itself. Each cell is a program
# and what its host has, in every reading and in both list orders (`../cuts-fixture.nix`), beside the
# control that keeps what the cut takes out.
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
    answer
    ask
    both
    cut
    has
    inBoth
    inc
    m
    marksOf
    members
    run
    try
    words
    ;
  inherit (aspects) guard pred;
  inherit (genMerge)
    mkDefault
    mkForce
    mkIf
    mkMerge
    ;
  # nobody supplies `home`: undecided
  open = pred.has "home";
  on = pred.has "host";
  off = pred.all [
    on
    (pred.not on)
  ];
  leaves = {
    x = m "x";
    y = m "y";
    z = m "z";
  };
  # a program whose host lists `h`, one set of definitions, or several with functions
  tree = h: d: o: {
    scopes.h = o h;
    defs = [ (leaves // d o) ];
  };
  withFns =
    fns: h: d: o:
    tree h d o // { fns = fns o; };
  named = extra: { name = "n"; } // m "n" // extra;
  a-cuts-x = m "a" // cut [ "x" ];
  through = holder: target: m holder // inc [ target ];

  shared =
    ca: cb:
    both (
      tree [ "a" "b" ] (o: {
        a = m "a" // cut ca // inc [ "s" ];
        b = m "b" // cut cb // inc [ "s" ];
        s =
          m "s"
          // inc (o [
            "x"
            "y"
          ]);
      })
    );
  routesDiffer =
    more:
    both (
      tree [ "a" "b" ] (o: {
        a = a-cuts-x // inc [ "s" ];
        b = m "b" // cut [ "y" ] // inc [ "s" ];
        s = m "s" // inc (o ([ "x" ] ++ more));
        x = through "x" "y";
      })
    );
  functionBelow =
    h:
    both (
      withFns (_: { f = { host, ... }: through "f" "x"; }) h (_: {
        a = a-cuts-x // inc [ "s" ];
        b = through "b" "s";
        s = through "s" "f";
      })
    );
  undecidedBelow =
    condition:
    ask "x" (
      tree [ "a" "b" ] (_: {
        a = a-cuts-x // inc [ "s" ];
        b = through "b" "s";
        s = through "s" "g";
        g = guard condition (through "g" "x");
      })
    );
  copiesIn =
    a: b:
    both (
      tree [ "a" "b" ] (_: {
        a = a // inc [ (named (inc [ "x" ])) ];
        b = b // inc [ (named (inc [ "x" ])) ];
      })
    );
  # the order, how many ids, and which are later copies of one
  listing =
    p:
    let
      node = (run p).projected.nodes.h;
      ids = node.elementIds.T;
    in
    {
      order = map (t: builtins.concatStringsSep "+" (marksOf t)) node.classes.T;
      copies = map (e: e.copy or 0) ids;
      ids = builtins.length (
        builtins.attrNames (
          builtins.listToAttrs (
            map (e: {
              name = e.id or e;
              value = null;
            }) ids
          )
        )
      );
    };
  behind =
    h: d:
    both (
      tree h (
        o:
        {
          a =
            m "a"
            // cut [ "r" ]
            // inc (o [
              "r"
              "y"
            ]);
          b = through "b" "r";
        }
        // d
      )
    );
  besideCut =
    condition:
    ask "x" (
      tree [ "a" "g" ] (_: {
        a = a-cuts-x // inc [ "s" ];
        g = guard condition (through "g" "s");
        s = through "s" "x";
      })
    );
  cutWhilePending =
    h: a:
    ask a (
      tree h (o: {
        a = a-cuts-x // inc [ "g" ];
        b = through "b" "g";
        g = guard open (
          m "g"
          // inc (o [
            "x"
            "y"
          ])
        );
      })
    );
  # one aspect, two definitions: a plain one brings x, one under a condition cuts it
  twoDefinitions = condition: o: {
    scopes.h = o [
      "a"
      "y"
    ];
    defs = o [
      (leaves // { a = through "a" "x"; })
      { a = guard condition (m "a2" // cut [ "x" ]); }
    ];
  };
  pendingBehind = cg: ca: o: {
    scopes.h = o [
      "g"
      "y"
    ];
    defs = [
      (
        leaves
        // {
          g = guard cg (through "g" "a");
          a = through "a" "x";
        }
      )
      { a = guard ca (m "a2" // cut [ "x" ]); }
    ];
  };
  holders =
    h:
    tree h (_: {
      a = a-cuts-x // inc [ "s" ];
      b = through "b" "s";
      s = through "s" "x";
    });
  rootCut =
    cuts: o:
    tree [ "a" "x" ] (_: { a = through "a" "x"; }) o
    // {
      inherit cuts;
      scopes = {
        h = o [
          "a"
          "x"
        ];
        k = o [
          "a"
          "x"
        ];
      };
    };
  # A part of the holder `f` for the host and a user, reached by two ways. The scope `z` binds the host alone,
  # so the part is an instance of its own.
  twoWays =
    {
      h ? [
        "a"
        "b"
      ],
      via ? "f",
      also ? { },
      part ? ({ host, user, ... }: through "part" "x"),
      ...
    }@p:
    o:
    withFns
      (_: {
        e = { host, ... }: through "e" "f";
        f = { host, ... }: m "f" // inc [ part ];
      })
      h
      (_: {
        a = a-cuts-x // inc [ "f" ];
        b = through "b" via;
        s = through "s" "f";
      })
      o
    // {
      scopes = {
        h = {
          members = o h;
          user = true;
        };
        z = {
          members = [ ];
          host = "h";
        };
      }
      // also;
    }
    // removeAttrs p [
      "h"
      "via"
      "also"
      "part"
    ];
  # The same part, written at a class key with an argument nobody supplies, so it is minted last. Its door
  # returns an include beside the class value.
  lastPart = {
    part = {
      writtenAtClassKey = "T";
      fn = { user, nobody, ... }: { marks = [ "part" ]; };
    };
    nodeKinds = {
      host = true;
      user = true;
      nobody = false;
    };
    wrap =
      ref: args:
      let
        r = ref args;
      in
      if (builtins.fromJSON args.id) ? nested then
        r
        // {
          right = r.right // {
            output = r.right.output // inc [ "x" ];
          };
        }
      else
        r;
  };
  twoLists =
    second:
    both (o: {
      scopes.h = [ "a" ];
      defs = o [
        (
          leaves
          // {
            a =
              a-cuts-x
              // inc [
                "x"
                "y"
                "z"
              ];
          }
        )
        { a = second; }
      ];
    });
  losing =
    winner:
    both (o: {
      scopes.h = [ "a" ];
      defs = o [
        (
          leaves
          // {
            a =
              m "a"
              // cut (mkDefault (throw "opened"))
              // inc [
                "x"
                "y"
              ];
          }
        )
        { a.without = winner; }
      ];
    });
  losingInFunction =
    winner:
    both (
      withFns (o: {
        f =
          { host, ... }:
          m "f"
          // cut (
            mkMerge (o [
              (mkDefault (throw "opened"))
              (mkIf false (throw "opened"))
              winner
            ])
          )
          // inc [
            "x"
            "y"
          ];
      }) [ "f" ] (_: { })
    );
  # Two functions of the user each hold an equal named value; one of them cuts what it includes for ann.
  copiesOfTwoUsers =
    cutFor:
    both (
      withFns (_: {
        f =
          { user, ... }:
          m "f-${user}"
          // cut (if builtins.elem user cutFor then [ "x" ] else [ ])
          // inc [ (named (inc [ "x" ])) ];
      }) [ "f" ] (_: { })
    );
  refuses = v: !(builtins.tryEval (builtins.deepSeq v v)).success;
  # `t` throws where it is opened, and nobody asks for it
  unread =
    h: d:
    has (run {
      scopes.h = h;
      defs = [ (leaves // d) ];
    }) "h";
in
{
  flake.tests.cuts = {
    test-a-route = {
      expr = {
        cut = both (
          tree [ "a" ] (_: {
            a = a-cuts-x // inc [ "x" ];
          })
        );
        another-route = both (
          tree [ "a" "b" ] (_: {
            a = a-cuts-x // inc [ "x" ];
            b = through "b" "x";
          })
        );
      };
      expected = {
        cut = "a";
        another-route = "a b x";
      };
    };
    test-a-shared-aspect = {
      expr = {
        every-route-cuts-x = shared [ "x" "y" ] [ "x" ];
        one-route-is-free-of-each = shared [ "x" ] [ "y" ];
      };
      expected = {
        every-route-cuts-x = "a b s y";
        one-route-is-free-of-each = "a b s x y";
      };
    };
    # A member is reached with nothing cut before any function has run; one that cuts what the member holds
    # takes nothing from it, whichever is listed first.
    test-a-member-keeps-what-a-function-cuts = {
      expr =
        let
          with' =
            h:
            both (
              withFns (_: { f = { host, ... }: through "f" "s" // cut [ "x" ]; }) h (_: {
                s = through "s" "x";
              })
            );
        in
        {
          listed = with' [
            "s"
            "f"
          ];
          not-listed = with' [ "f" ];
        };
      expected = {
        listed = "f s x";
        not-listed = "f s";
      };
    };
    # A scope walks as if nothing were cut until it meets its first cut. What it reached before stays reached,
    # and what a function leads to is asked whether it cuts: a static aspect, inline content, and a guard
    # written in place, which is delivered through no function (the membership graph lists it for none).
    test-the-first-cut-a-scope-meets = {
      expr = {
        reached-before = both (
          withFns (_: {
            f = { host, ... }: through "f" "x";
            g = { host, ... }: through "g" "f" // cut [ "x" ];
          }) [ "f" "g" ] (_: { })
        );
        a-static-aspect-below-a-function = both (
          withFns (_: { f = { host, ... }: through "f" "s"; }) [ "f" ] (o: {
            s =
              m "s"
              // cut [ "x" ]
              // inc (o [
                "x"
                "y"
              ]);
          })
        );
        inline-content-in-a-function = both (
          withFns (o: {
            f =
              { host, ... }:
              m "f"
              // inc [
                (
                  m "i"
                  // cut [ "x" ]
                  // inc (o [
                    "x"
                    "y"
                  ])
                )
              ];
          }) [ "f" ] (_: { })
        );
        a-guard-in-place-below-a-function = inBoth (r: words (members r "h")) (
          withFns (_: { f = { host, ... }: through "f" "s" // cut [ "y" ]; }) [ "f" ] (o: {
            s =
              m "s"
              // inc [
                (guard on (
                  m "placed"
                  // inc (o [
                    "x"
                    "y"
                  ])
                ))
              ];
          })
        );
      };
      expected = {
        reached-before = "f g x";
        a-static-aspect-below-a-function = "f s y";
        inline-content-in-a-function = "f i y";
        a-guard-in-place-below-a-function = "f s";
      };
    };
    # Every 41st of the programs over two functions, a static aspect and a target: who lists what, who cuts the
    # target, `g` a function of the host or of each user. The answers in `../cuts-enumerated.json` come from a
    # plain fixpoint over visits written apart from the library; a program that differs is shown.
    test-enumerated-programs =
      let
        programs = builtins.fromJSON (builtins.readFile ../cuts-enumerated.json);
        wrong =
          i:
          let
            p = builtins.elemAt programs i;
            named' =
              n: u:
              m (if u == null then n else "${n}@${u}")
              // inc p.includes.${n}
              // cut (if builtins.elem n p.cuts then [ "x" ] else [ ]);
            r = run {
              scopes.h = p.lists;
              fns = {
                f = { host, ... }: named' "f" null;
                g = if p.perUser then ({ user, ... }: named' "g" user) else ({ host, ... }: named' "g" null);
              };
              defs = [
                {
                  s = named' "s" null;
                  x = m "x";
                }
              ];
            };
            placeOf =
              place:
              let
                user = r.instances.vertices.${place}.formals.user or null;
                aspect = builtins.head r.instances.instantiates.${place};
              in
              if !(r.instances.instantiates ? ${place}) then
                place
              else if user == null then
                aspect
              else
                "${aspect}@${if user == F.src "ann" then "ann" else "bob"}";
            stopped = r.instances.cut.h.decided;
            got = {
              has = has r "h";
              stopped = F.sort (
                builtins.concatMap (place: map (id: "${placeOf place} ${id}") stopped.${place}) (
                  builtins.attrNames stopped
                )
              );
            };
            want = {
              has = words p.has;
              inherit (p) stopped;
            };
          in
          if got == want then [ ] else [ { inherit p got; } ];
      in
      {
        expr = {
          programs = builtins.length programs;
          wrong = builtins.concatMap wrong (builtins.genList (i: i) (builtins.length programs));
        };
        expected = {
          programs = 154;
          wrong = [ ];
        };
      };
    test-routes-that-differ = {
      expr = {
        x-comes-by-a-route-that-cuts-y = routesDiffer [ ];
        y-has-a-route-of-its-own = routesDiffer [ "y" ];
      };
      expected = {
        x-comes-by-a-route-that-cuts-y = "a b s x";
        y-has-a-route-of-its-own = "a b s x y";
      };
    };
    test-one-user-cuts-what-the-other-keeps = {
      expr = both (
        withFns
          (_: {
            f =
              { user, ... }:
              m "f-${user}" // cut ([ "y" ] ++ (if user == "bob" then [ "x" ] else [ ])) // inc [ "s" ];
            g = { user, ... }: m "g-${user}";
          })
          [ "f" ]
          (o: {
            s =
              m "s"
              // inc (o [
                "g"
                "x"
                "y"
              ]);
          })
      );
      expected = "f-ann f-bob g-ann g-bob s x";
    };
    test-a-cut-matters-below-a-function = {
      expr = {
        both = functionBelow [
          "a"
          "b"
        ];
        cut-alone = functionBelow [ "a" ];
      };
      expected = {
        both = "a b f s x";
        cut-alone = "a f s";
      };
    };
    test-a-cut-matters-behind-what-is-undecided = {
      expr = {
        undecided = undecidedBelow open;
        decided = undecidedBelow on;
      };
      expected = {
        undecided = "undecided";
        decided = "yes";
      };
    };
    test-equal-copies-lead-to-what-any-of-them-reaches = {
      expr = {
        both-cut = copiesIn (cut [ "x" ]) (cut [ "x" ]);
        the-first = copiesIn (cut [ "x" ]) { };
        the-second = copiesIn { } (cut [ "x" ]);
        in-two-instances = copiesOfTwoUsers [ "ann" ];
        in-two-instances-that-both-cut = copiesOfTwoUsers [
          "ann"
          "bob"
        ];
      };
      expected = {
        both-cut = "n";
        the-first = "n x";
        the-second = "n x";
        in-two-instances = "f-ann f-bob n x";
        in-two-instances-that-both-cut = "f-ann f-bob n";
      };
    };
    test-order-and-ids-of-equal-copies = {
      expr =
        let
          with' =
            ca: cb:
            listing (
              tree [ "a" "b" ] (_: {
                a =
                  ca
                  // inc [
                    (named (inc [
                      "x"
                      "y"
                    ]))
                  ];
                b =
                  cb
                  // inc [
                    (named (inc [
                      "x"
                      "y"
                    ]))
                  ];
              }) (xs: xs)
            );
        in
        {
          cut = with' (cut [ "x" ]) (cut [ "y" ]);
          free = with' { } { };
        };
      expected = {
        cut = {
          order = [
            "n"
            "x"
            "y"
          ];
          copies = [
            0
            0
            0
          ];
          ids = 3;
        };
        free = {
          order = [
            "n"
            "x"
            "y"
          ];
          copies = [
            0
            0
            0
          ];
          ids = 3;
        };
      };
    };
    # Two values that differ share an id where a third, at another node, equals both: a later one has a number.
    test-a-copy-number-counts-what-the-node-receives = {
      expr =
        let
          holding = v: { includes = [ (named { meta.v = v; }) ]; };
          at =
            r:
            (listing {
              scopes = {
                h = [ "r" ];
                k = [ "p" ];
              };
              defs = [
                {
                  r =
                    r
                    // inc [
                      "a"
                      "b"
                    ];
                  a = holding 9007199254740993;
                  b = holding 9007199254740992;
                  p = holding 9007199254740992.0;
                }
              ];
            }).copies;
        in
        {
          cut = at (cut [ "a" ]);
          free = at { };
        };
      expected = {
        cut = [ 0 ];
        free = [
          0
          1
        ];
      };
    };
    # Declaring the key moves nothing where nothing uses it: not what a node has, not its order, not an id, not
    # one edge of the graph, in either order and through either reading.
    test-a-key-nobody-uses-moves-nothing = {
      expr =
        let
          program = keyed: {
            inherit keyed;
            scopes = {
              h = [
                "g"
                "a"
                "b"
                "off"
              ];
              k = [
                "a"
                "f"
              ];
            };
            fns = {
              g = { user, ... }: through "g-${user}" "f";
              f =
                { host, ... }:
                m "f"
                // inc [
                  ({ user, ... }: through "part-${user}" "s")
                  (named (inc [ "x" ]))
                  "s"
                ];
            };
            defs = [
              (
                leaves
                // {
                  a =
                    m "a"
                    // inc [
                      "s"
                      "f"
                    ];
                  b =
                    m "b"
                    // inc [
                      "y"
                      (m "inline" // inc [ "z" ])
                    ];
                  s =
                    m "s"
                    // inc [
                      "y"
                      "x"
                    ];
                  off = guard off (m "off");
                }
              )
            ];
          };
          read =
            keyed:
            let
              r = run (program keyed);
              of = instances: h: {
                order = map (t: builtins.concatStringsSep "+" (marksOf t)) instances.nodes.${h}.classes.T;
                inherit (instances.nodes.${h}) elementIds;
                occurrences = instances.occurrenceIds.${h};
                graph = {
                  inherit (instances.occurrenceGraph.${h}) roots undecided;
                  edges = builtins.mapAttrs (_: i: i.successors) instances.occurrenceGraph.${h}.items;
                };
                asked = {
                  inherit (instances.membershipGraph.${h}) roots undecided;
                  edges = builtins.mapAttrs (_: i: i.successors) instances.membershipGraph.${h}.items;
                };
              };
              both' = options: {
                h = of (r.projectWith ({ inherit (r) instances; } // options)) "h";
                k = of (r.projectWith ({ inherit (r) instances; } // options)) "k";
              };
            in
            {
              shortlex = both' { };
              preorder = both' { order = "preorder"; };
            };
          with' = read true;
        in
        {
          same = with' == read false;
          order = with'.shortlex.h.order;
        };
      expected = {
        same = true;
        order = [
          "g-ann"
          "g-bob"
          "a"
          "b"
          "f"
          "s"
          "y"
          "inline"
          "part-ann"
          "part-bob"
          "n"
          "x"
          "z"
        ];
      };
    };
    test-the-list-is-part-of-a-values-identity = {
      expr =
        let
          with' =
            b:
            listing (
              tree [ "a" "b" ] (_: {
                a = inc [ (named (cut [ "x" ] // inc [ "x" ])) ];
                b = inc [ (named (b // inc [ "x" ])) ];
              }) (xs: xs)
            );
        in
        {
          differ = with' { };
          equal = with' (cut [ "x" ]);
        };
      expected = {
        differ = {
          order = [
            "n"
            "n"
            "x"
          ];
          copies = [
            0
            0
            0
          ];
          ids = 3;
        };
        equal = {
          order = [ "n" ];
          copies = [ 0 ];
          ids = 1;
        };
      };
    };
    test-inline-content-cuts-below-itself = {
      expr =
        let
          with' =
            i:
            both (
              tree [ "a" ] (o: {
                a = inc [
                  (
                    m "i"
                    // i
                    // inc (o [
                      "x"
                      "y"
                    ])
                  )
                ];
              })
            );
        in
        {
          cut = with' (cut [ "x" ]);
          free = with' { };
        };
      expected = {
        cut = "i y";
        free = "i x y";
      };
    };
    test-a-cut-aspect-cuts-nothing = {
      expr =
        let
          with' =
            h:
            both (
              tree h (o: {
                c =
                  m "c"
                  // cut [ "a" ]
                  // inc (o [
                    "a"
                    "x"
                  ]);
                a = a-cuts-x // inc [ "x" ];
              })
            );
        in
        {
          a-is-cut = with' [ "c" ];
          a-is-listed-too = with' [
            "a"
            "c"
          ];
        };
      expected = {
        a-is-cut = "c x";
        a-is-listed-too = "a c x";
      };
    };
    test-a-functions-result-cuts-below-it = {
      expr =
        let
          with' =
            h:
            both (
              withFns (o: {
                f =
                  { host, ... }:
                  m "f"
                  // cut [ "x" ]
                  // inc (o [
                    "x"
                    "y"
                  ]);
              }) h (_: { })
            );
        in
        {
          alone = with' [ "f" ];
          x-is-listed-too = with' [
            "f"
            "x"
          ];
        };
      expected = {
        alone = "f y";
        x-is-listed-too = "f x y";
      };
    };
    # The edge to a part names its holder's aspect, and no cut of that aspect is meant by it: the part stands,
    # and leads on to what it includes.
    test-a-holder-keeps-its-own-parts = {
      expr =
        let
          with' =
            more:
            both (
              withFns (o: {
                t = { host, ... }: m "t";
                f =
                  { host, ... }:
                  m "f" // cut [ "f" ] // inc (o ([ ({ user, ... }: through "own-${user}" "t") ] ++ more));
              }) [ "f" ] (_: { })
            );
        in
        {
          alone = with' [ ];
          beside-a-reference-to-itself = with' [ "f" ];
        };
      expected = {
        alone = "f own-ann own-bob t";
        beside-a-reference-to-itself = "f own-ann own-bob t";
      };
    };
    test-nothing-is-asked-behind-a-cut = {
      expr = {
        undecided = behind [ "a" ] { r = guard open (m "r"); };
        a-foreign-include = behind [ "a" ] {
          r =
            m "r"
            // inc [
              (aspects.keyRef {
                origin = [ "elsewhere" ];
                path = [ "z" ];
              })
            ];
        };
        a-function-that-throws = both (
          withFns (_: { t = { host, ... }: throw "applied"; }) [ "a" ] (o: {
            a =
              m "a"
              // cut [ "t" ]
              // inc (o [
                "t"
                "y"
              ]);
          })
        );
        the-answer-is-no = ask "g" (
          tree [ "a" ] (_: {
            a =
              m "a"
              // cut [ "g" ]
              // inc [
                "g"
                "y"
              ];
            g = guard open (m "g");
          })
        );
      };
      expected = {
        undecided = "a y";
        a-foreign-include = "a y";
        a-function-that-throws = "a y";
        the-answer-is-no = "no";
      };
    };
    test-another-route-asks-again = {
      expr = {
        undecided =
          (behind [
            "a"
            "b"
          ] { r = guard open (m "r"); }).projected;
        a-foreign-include =
          (behind
            [
              "a"
              "b"
            ]
            {
              r =
                m "r"
                // inc [
                  (aspects.keyRef {
                    origin = [ "elsewhere" ];
                    path = [ "z" ];
                  })
                ];
            }
          ).projected;
        a-function = both (
          withFns (_: { t = { host, ... }: m "t"; }) [ "a" "t" ] (o: {
            a =
              m "a"
              // cut [ "t" ]
              // inc (o [
                "t"
                "y"
              ]);
          })
        );
      };
      expected = {
        undecided = "REFUSED";
        a-foreign-include = "REFUSED";
        a-function = "a t y";
      };
    };
    test-an-undecided-cut-takes-nothing-away-elsewhere = {
      expr = ask "x" (
        tree [ "g" "x" ] (_: {
          g = guard open (m "g" // cut [ "x" ] // inc [ "x" ]);
        })
      );
      expected = "yes";
    };
    test-what-is-undecided-beside-a-cut-stays-open = {
      expr = {
        undecided = besideCut open;
        decided = besideCut on;
      };
      expected = {
        undecided = "undecided";
        decided = "yes";
      };
    };
    test-a-cut-in-force-at-an-undecided-guard = {
      expr = {
        one-route = map (cutWhilePending [ "a" ]) [
          "x"
          "y"
        ];
        a-second-route =
          map
            (cutWhilePending [
              "a"
              "b"
            ])
            [
              "x"
              "y"
            ];
      };
      expected = {
        one-route = [
          "no"
          "undecided"
        ];
        a-second-route = [
          "undecided"
          "undecided"
        ];
      };
    };
    test-a-definition-that-cuts-is-decided-first = {
      expr = {
        open = both (twoDefinitions open);
        on = both (twoDefinitions on);
        off = both (twoDefinitions off);
      };
      expected = {
        open = "REFUSED";
        on = "a a2 y";
        off = "a x y";
      };
    };
    test-a-guards-own-cut-comes-only-with-it = {
      expr = {
        both-open = ask "x" (pendingBehind open open);
        the-cut-is-off = ask "x" (pendingBehind on off);
      };
      expected = {
        both-open = "undecided";
        the-cut-is-off = "yes";
      };
    };
    test-two-holders-of-one-aspect = {
      expr = {
        a = both (holders [ "a" ]);
        b = both (holders [ "b" ]);
        a-and-b = both (holders [
          "a"
          "b"
        ]);
        # `successors` are the union of all routes: from a's item they lead on to x, which b brings
        followed-from-a =
          let
            r = run (
              holders [
                "a"
                "b"
              ] (xs: xs)
            );
            g = r.projected.occurrenceGraph.h;
          in
          words (
            F.sort (
              builtins.concatMap (x: marksOf g.items.${x.key}.entry.T) (
                builtins.genericClosure {
                  startSet = [ { key = builtins.head g.roots; } ];
                  operator = x: map (key: { inherit key; }) g.items.${x.key}.successors;
                }
              )
            )
          );
      };
      expected = {
        a = "a s";
        b = "b s x";
        a-and-b = "a b s x";
        followed-from-a = "a s x";
      };
    };
    test-a-scope-cuts-for-itself-alone = {
      expr = {
        h = both (rootCut {
          h = [ "x" ];
        });
        its-peer = inBoth (r: has r "k") (rootCut {
          h = [ "x" ];
        });
        nothing-cut = both (rootCut { });
      };
      expected = {
        h = "a";
        its-peer = "a x";
        nothing-cut = "a x";
      };
    };
    # What a framework does while an exclusion of its own is not decided: it asks with the cut and without.
    test-a-cut-that-is-still-open-bounds-the-answer = {
      expr =
        let
          asked = cuts: a: ask a (rootCut cuts);
          bounded =
            a:
            let
              least = asked { h = [ "x" ]; } a;
              most = asked { } a;
            in
            if least == most then least else "undecided";
        in
        map bounded [
          "a"
          "x"
          "y"
        ];
      expected = [
        "yes"
        "undecided"
        "no"
      ];
    };
    test-a-cycle-keeps-its-first-occurrence = {
      expr = both (
        tree [ "a" ] (_: {
          a = through "a" "b";
          b = m "b" // cut [ "a" ] // inc [ "a" ];
        })
      );
      expected = "a b";
    };
    # Neither the order of the ways to a holder, nor how late one arrives, nor which scope is asked first
    # decides what its part leads to.
    test-every-way-to-a-holder-counts-for-its-parts = {
      expr = {
        two-ways = both (twoWays { });
        by-a-further-hop = both (twoWays {
          via = "s";
        });
        # b's own function has to run before its way is known
        one-is-later = both (twoWays {
          via = "e";
        });
        another-scope-first = inBoth (r: builtins.seq (has r "k") (has r "h")) (twoWays {
          also.k = [ "a" ];
        });
        the-cutting-way-alone = both (twoWays {
          h = [ "a" ];
        });
        # f is reached first where t is cut, a pass later where u is: it leads to both
        each-cuts-another = both (
          withFns
            (_: {
              f =
                { host, ... }:
                m "f"
                // inc [
                  "t"
                  "u"
                ];
              e = { host, ... }: m "e" // cut [ "u" ] // inc [ "f" ];
              t = { host, ... }: m "t";
              u = { host, ... }: m "u";
            })
            [
              "a"
              "e"
            ]
            (_: {
              a = m "a" // cut [ "t" ] // inc [ "f" ];
            })
        );
        delivered-once =
          let
            r = run (twoWays { } (xs: xs));
          in
          words (map (t: words (marksOf t)) r.projected.nodes.h.classes.T);
      };
      expected = {
        two-ways = "a b f part x";
        by-a-further-hop = "a b f part s x";
        one-is-later = "a b e f part x";
        another-scope-first = "a b f part x";
        the-cutting-way-alone = "a f part";
        each-cuts-another = "a e f t u";
        delivered-once = "a b f part x";
      };
    };
    test-a-part-minted-last-has-its-ways-too = {
      expr = {
        two-ways = both (twoWays lastPart);
        the-cutting-way-alone = both (twoWays (lastPart // { h = [ "a" ]; }));
      };
      expected = {
        two-ways = "a b f part x";
        the-cutting-way-alone = "a f part";
      };
    };
    test-every-enabled-list-counts = {
      expr = {
        two = twoLists (m "a2" // cut [ "y" ]);
        one-is-off = twoLists (mkIf false (m "a2" // cut [ "y" ]));
        in-a-functions-result = both (
          withFns (o: {
            f =
              { host, ... }:
              m "f"
              // cut (
                mkMerge (o [
                  [ "x" ]
                  [ "y" ]
                ])
              )
              // inc [
                "x"
                "y"
                "z"
              ];
          }) [ "f" ] (_: { })
        );
      };
      expected = {
        two = "a a2 z";
        one-is-off = "a y z";
        in-a-functions-result = "f z";
      };
    };
    test-a-list-that-loses-is-not-opened = {
      expr = {
        to-an-empty-one = losing (mkForce [ ]);
        to-an-ordinary-one = losing [ "x" ];
        in-a-functions-result = losingInFunction (mkForce [ ]);
        in-a-functions-result-to-an-ordinary-one = losingInFunction [ "x" ];
      };
      expected = {
        to-an-empty-one = "a x y";
        to-an-ordinary-one = "a y";
        in-a-functions-result = "f x y";
        in-a-functions-result-to-an-ordinary-one = "f y";
      };
    };
    test-a-list-nobody-reaches-is-not-opened = {
      expr = {
        not-listed = unread [ "y" ] { a = m "a" // cut (throw "opened"); };
        behind-a-cut = unread [ "c" ] {
          c =
            m "c"
            // cut [ "a" ]
            // inc [
              "a"
              "y"
            ];
          a = m "a" // cut (throw "opened") // inc [ "x" ];
        };
        # delivery reads every declaration's sites, cut or not; the question about one node does not
        an-include-list-behind-a-cut = words (
          members (run {
            scopes.h = [ "c" ];
            defs = [
              (
                leaves
                // {
                  c =
                    m "c"
                    // cut [ "a" ]
                    // inc [
                      "a"
                      "y"
                    ];
                  a = m "a" // {
                    includes = throw "opened";
                  };
                }
              )
            ];
          }) "h"
        );
        at-another-scope =
          let
            r = run {
              scopes = {
                h = [ "y" ];
                k = [ "a" ];
              };
              defs = [ (leaves // { a = m "a" // cut (throw "opened"); }) ];
            };
          in
          words (members r "h");
        a-function-at-another-scope =
          let
            r = run {
              scopes = {
                h = [ "y" ];
                k = [ "t" ];
              };
              fns.t = { host, ... }: throw "applied";
              defs = [ leaves ];
            };
          in
          words (members r "h");
        where-it-is-read = refuses (unread [ "a" ] { a = m "a" // cut (throw "opened"); } == "a");
        control = try (unread [ "a" ] { a = m "a" // cut (throw "opened"); });
      };
      expected = {
        not-listed = "y";
        behind-a-cut = "c y";
        an-include-list-behind-a-cut = "c y";
        at-another-scope = "y";
        a-function-at-another-scope = "y";
        where-it-is-read = false;
        control = "REFUSED";
      };
    };
    # A tree that cuts is never delivered as if it did not: where nothing says what was cut, it is refused.
    test-a-cut-nobody-answered-is-refused = {
      expr =
        let
          program = a: {
            scopes.h = [ "a" ];
            defs = [ (leaves // { inherit a; }) ];
          };
          without = r: options: {
            nodes = try (words (map (t: words (marksOf t)) (r.projectWith options).nodes.h.classes.T));
            asked = try (builtins.length (builtins.attrNames (r.projectWith options).membershipGraph.h.items));
          };
          cutting = run (program (a-cuts-x // inc [ "x" ]));
          free = run (program (through "a" "x"));
        in
        {
          no-relation = without cutting { };
          a-relation-without-the-answer = without cutting {
            instances = cutting.instances // {
              cut = null;
            };
          };
          a-relation-that-does-not-know-the-node = without cutting {
            instances = cutting.instances // {
              cut = { };
            };
          };
          an-empty-answer = without free { instances = free.instances; };
          nothing-listed = without free { };
        };
      expected = {
        no-relation = {
          nodes = "REFUSED";
          asked = "REFUSED";
        };
        a-relation-without-the-answer = {
          nodes = "REFUSED";
          asked = "REFUSED";
        };
        a-relation-that-does-not-know-the-node = {
          nodes = "REFUSED";
          asked = "REFUSED";
        };
        an-empty-answer = {
          nodes = "a x";
          asked = 2;
        };
        nothing-listed = {
          nodes = "a x";
          asked = 2;
        };
      };
    };
    # A record of what was cut can be written by hand. A right one is served; one of another shape is refused
    # wherever it is read, on both roads, and nothing that is cut is delivered in its place.
    test-a-record-written-by-hand =
      let
        r = run {
          scopes = {
            h = [ "a" ];
            k = [ "y" ];
          };
          defs = [ (leaves // { a = a-cuts-x // inc [ "x" ]; }) ];
        };
        open' = run {
          scopes.h = [ "a" ];
          defs = [
            (
              leaves
              // {
                a = a-cuts-x // inc [ "g" ];
                g = guard open (through "g" "x");
              }
            )
          ];
        };
        with' =
          r: h:
          let
            p = r.projectWith {
              instances = r.instances // {
                cut = r.instances.cut // {
                  inherit h;
                };
              };
            };
            g = p.membershipGraph.h;
            walked = builtins.genericClosure {
              startSet = map (key: { inherit key; }) g.roots;
              operator = x: map (key: { inherit key; }) (g.itemAt x.key).successors;
            };
          in
          {
            built = try (words (map (t: words (marksOf t)) p.nodes.h.classes.T));
            asked = try (words (map (x: words (marksOf (g.itemAt x.key).entry.T)) walked));
            behind = try (builtins.length (builtins.attrNames g.undecided.behind));
          };
        both' = row: { inherit (with' r row) built asked; };
        full = decided: {
          inherit decided;
          pending = { };
        };
      in
      {
        expr = {
          right = both' (full {
            a = [ "x" ];
          });
          empty = both' (full { });
          no-map = both' (full [ ]);
          no-fields = both' { };
          no-pending = both' { decided.a = [ "x" ]; };
          no-record = both' [ ];
          no-list = both' (full {
            a = "x";
          });
          no-id = both' (full {
            a = [ 1 ];
          });
          # what nobody reads is not judged: a peer's record, and the pending map where nothing is open
          a-broken-peer =
            let
              p = r.projectWith {
                instances = r.instances // {
                  cut = {
                    inherit (r.instances.cut) h;
                    k = throw "opened";
                  };
                };
              };
            in
            words (map (t: words (marksOf t)) p.nodes.h.classes.T);
          a-malformed-peer = {
            h = both' (r.instances.cut.h // { });
            k =
              let
                p = r.projectWith {
                  instances = r.instances // {
                    cut = {
                      h = [ ];
                      inherit (r.instances.cut) k;
                    };
                  };
                };
              in
              words (map (t: words (marksOf t)) p.nodes.k.classes.T);
          };
          pending-unread =
            (with' r {
              decided.a = [ "x" ];
              pending = throw "opened";
            }).built;
          pending-read =
            map
              (
                pending:
                (with' open' {
                  decided = { };
                  inherit pending;
                }).behind
              )
              [
                { g = [ "x" ]; }
                [ ]
                { g = "x"; }
                { g = [ 1 ]; }
              ];
        };
        expected =
          let
            refused = {
              built = "REFUSED";
              asked = "REFUSED";
            };
          in
          {
            right = {
              built = "a";
              asked = "a";
            };
            empty = {
              built = "a x";
              asked = "a x";
            };
            no-map = refused;
            no-fields = refused;
            no-pending = refused;
            no-record = refused;
            no-list = refused;
            no-id = refused;
            a-broken-peer = "a";
            a-malformed-peer = {
              h = {
                built = "a";
                asked = "a";
              };
              k = "y";
            };
            pending-unread = "a";
            pending-read = [
              1
              "REFUSED"
              "REFUSED"
              "REFUSED"
            ];
          };
      };
    test-a-relation-without-the-field-is-refused = {
      expr =
        let
          r = run {
            scopes.h = [ "a" ];
            defs = [
              leaves
              { a = m "a"; }
            ];
          };
          with' = instances: refuses (r.projectWith { inherit instances; }).nodes.h.classes.T;
        in
        {
          absent = with' (removeAttrs r.instances [ "cut" ]);
          no-set = with' (r.instances // { cut = [ ]; });
          as-published = with' r.instances;
        };
      expected = {
        absent = true;
        no-set = true;
        as-published = false;
      };
    };
    test-the-answer-of-a-reader = {
      expr =
        let
          r = run (
            holders [
              "a"
              "b"
            ] (xs: xs)
          );
        in
        map (answer r "h") [
          "s"
          "x"
          "y"
        ];
      expected = [
        "yes"
        "yes"
        "no"
      ];
    };
  };
}
