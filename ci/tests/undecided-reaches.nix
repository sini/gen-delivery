# WHAT NOTHING DECIDED IS PUBLISHED BESIDE THE ITEMS (`project(...).occurrenceGraph.<node>.undecided`).
#
# A guard whose condition reads a coordinate nobody supplies is neither on nor off. The order refuses it
# by name; the item table only lacks it, and whoever asks the table "is `a` there?" would hear "no". The
# record names these reaches, so a reader refuses an aspect that is undecided or stands behind one, and
# answers for every other. The reader here (`ask`) is a consumer's, written against the record alone. The
# red arm is `tableOnly`, which reads the items and nothing else: it answers "no" for what nobody decided.
{
  aspects,
  genDelivery,
  genMerge,
  term,
  ...
}:
let
  inherit (aspects) guard pred;
  on = pred.has "host";
  # nobody supplies `home`
  open = pred.has "home";
  off = pred.all [
    on
    (pred.not on)
  ];
  marked = n: { T.marks = [ n ]; };
  holds = includes: { inherit includes; };
  cnf = {
    # an open world: a coordinate no scope supplies is unknown, not absent
    nodeKinds = null;
    keySemantics.T.category = "class";
  };
  src = n: "entity:${builtins.hashString "sha256" n}";
  at = parent: key: n: {
    inherit parent key;
    identity = src n;
    marked = false;
    bindings = { };
  };
  run =
    {
      defs,
      members ? [ "n" ],
      # without the relation, a node that reaches no guard is read on the path all such nodes share
      minted ? true,
    }:
    let
      values =
        (genMerge.evalModuleTree { } [
          ((aspects.mkAspectSchema cnf).mkAspectModule { })
          {
            aspects = {
              a = marked "a";
              c = marked "c";
              d = marked "d";
            }
            // defs;
          }
        ]).config;
      instances =
        aspects.instancesFor cnf values.aspects
          {
            suppliers = {
              ${src "h"}.host = "h";
              ${src "ann"}.user = "ann";
              ${src "bob"}.user = "bob";
            };
            containment = {
              h = at null "host" "h";
              ann = at "h" "user" "ann";
              bob = at "h" "user" "bob";
            };
            cuts = { };
          }
          {
            h = {
              inherit members;
              sources.host = src "h";
            };
          };
    in
    {
      inherit instances;
      g =
        (genDelivery.project (
          { selectNodes = _: { h.aspects = members; }; } // (if minted then { inherit instances; } else { })
        ) cnf values).occurrenceGraph.h;
    };
  # The aspect an item stands for: a guard's instance stands for the guard.
  aspectOf =
    r: k:
    let
      e = r.g.items.${k}.eid;
      id = e.id or e;
    in
    builtins.head (r.instances.instantiates.${toString id} or [ (toString id) ]);
  closure =
    keys: next:
    map (x: x.key) (
      builtins.genericClosure {
        startSet = map (key: { inherit key; }) keys;
        operator = x: map (key: { inherit key; }) (next x.key);
      }
    );
  # Is `x` there, once the aspects in `cut` are taken out with all that only they lead to?
  ask =
    r: cut: x:
    let
      inherit (r.g) undecided;
      kept = builtins.filter (id: !(builtins.elem id cut));
      stays = builtins.filter (k: !(builtins.elem (aspectOf r k) cut));
      rowOf =
        k:
        undecided.items.${k} or (
          r.g.items.${k}
          // {
            aspects = [ ];
            opaque = false;
          }
        );
      items = closure (stays undecided.roots.successors) (k: stays (rowOf k).successors);
      behind = closure (kept (
        undecided.roots.aspects ++ builtins.concatMap (k: (rowOf k).aspects) items
      )) (id: kept undecided.behind.${id}.aspects);
    in
    if builtins.any (k: aspectOf r k == x) items then
      "yes"
    else if
      builtins.elem x behind
      || builtins.any (id: undecided.behind.${id}.opaque) behind
      || builtins.any (k: (rowOf k).opaque) items
    then
      "undecided"
    else
      "no";
  asked = [
    "a"
    "c"
    "d"
  ];
  without = cut: defs: map (ask (run { inherit defs; }) cut) asked;
  answers = without [ ];
  tableOnly =
    defs:
    let
      r = run { inherit defs; };
      names = map (aspectOf r) (builtins.attrNames r.g.items);
    in
    map (x: if builtins.elem x names then "yes" else "no") asked;
  # `n` lists these, and `c`.
  lists = includes: {
    n = marked "n" // holds (includes ++ [ "c" ]);
  };
  # `n` lists an undecided guard `r` that holds these, and `c`.
  behindOpen = includes: lists [ "r" ] // { r = guard open (holds includes); };
  isOpen.a = guard open (marked "a");
  refused = [
    "undecided"
    "yes"
    "no"
  ];
  # nothing can be ruled out
  unnamed = [
    "undecided"
    "yes"
    "undecided"
  ];
  absent = [
    "no"
    "yes"
    "no"
  ];
  present = [
    "yes"
    "yes"
    "no"
  ];
in
{
  # `a` is refused where it is the undecided guard and where it stands behind one, at any depth; `c`,
  # listed plainly, and `d`, listed nowhere, still answer.
  flake.tests.undecided-reaches.test-only-what-could-be-there-is-refused = {
    expr = {
      itself = answers (lists [ "a" ] // isOpen);
      behind = answers (behindOpen [ "a" ]);
      behindTwo = answers (behindOpen [ "m" ] // { m = holds [ "a" ]; });
      inAFiredGuard = answers (lists [ "r" ] // { r = guard on (holds [ "a" ]); } // isOpen);
      behindAndListed = answers (
        behindOpen [ "a" ]
        // lists [
          "r"
          "a"
        ]
      );
      member = map (ask (run {
        defs = isOpen;
        members = [
          "a"
          "c"
        ];
      }) [ ]) asked;
      # what only a run could name may be anything, so it refuses every "no"
      onlyARunNames = answers (behindOpen [ (term.readCtx "home" [ ]) ]);
      tableOnly = {
        itself = tableOnly (lists [ "a" ] // isOpen);
        behind = tableOnly (behindOpen [ "a" ]);
      };
    };
    expected = {
      itself = refused;
      behind = refused;
      behindTwo = refused;
      inAFiredGuard = refused;
      behindAndListed = present;
      member = refused;
      onlyARunNames = unnamed;
      tableOnly = {
        itself = absent;
        behind = absent;
      };
    };
  };

  # Inline content behind the guard is followed through its own includes, and refuses nothing by itself.
  flake.tests.undecided-reaches.test-inline-content-is-followed = {
    expr = builtins.mapAttrs (_: answers) {
      setsOnly = behindOpen [ (marked "y") ];
      writtenOnTheList = lists [ (guard open (marked "y")) ];
      bringsA = behindOpen [ (holds [ (holds [ "a" ]) ]) ];
      bringsANamed = behindOpen [ (holds [ "a" ] // { name = "tape"; }) ];
      besideA = behindOpen [
        (marked "y")
        "a"
      ];
      onTheListBringsA = lists [ (guard open (holds [ "a" ])) ];
    };
    expected = {
      setsOnly = absent;
      writtenOnTheList = absent;
      bringsA = refused;
      bringsANamed = refused;
      besideA = refused;
      onTheListBringsA = refused;
    };
  };

  # An include that no aspect of this tree can be named for: a guard left in a fired guard's body, both
  # conditions true, and a reference into another tree. It may be anything, so the item that holds it says
  # so, and what is listed beside it still answers. CONTROLS: the same with the inner guard declared, and
  # the holder excluded.
  flake.tests.undecided-reaches.test-an-include-nobody-can-name-is-said-at-its-item =
    let
      inner = guard on (holds [ "a" ]);
      left = lists [ "r" ] // {
        r = guard on (holds [ inner ]);
      };
      elsewhere = lists [
        (aspects.keyRef {
          origin = [ "elsewhere" ];
          path = [ "x" ];
        })
      ];
    in
    {
      expr = {
        guardInAGuard = answers left;
        otherTree = answers elsewhere;
        otherTreeOnTheSharedPath = map (ask (run {
          defs = elsewhere;
          minted = false;
        }) [ ]) asked;
        declared = answers (
          lists [ "r" ]
          // {
            r = guard on (holds [ "s" ]);
            s = inner;
          }
        );
        holderExcluded = without [ "r" ] left;
        tableOnly = tableOnly left;
      };
      expected = {
        guardInAGuard = unnamed;
        otherTree = unnamed;
        otherTreeOnTheSharedPath = unnamed;
        declared = present;
        holderExcluded = absent;
        tableOnly = absent;
      };
    };

  # A reader can take excluded aspects out first: the record says which item or guard leads to what.
  # CONTROL: `a` behind a second guard stays refused.
  flake.tests.undecided-reaches.test-excluded-aspects-can-be-left-out = {
    expr = {
      itself = without [ "a" ] (lists [ "a" ] // isOpen);
      theGuardBeforeIt = without [ "r" ] (behindOpen [ "a" ]);
      theRoleBetween = without [ "m" ] (behindOpen [ "m" ] // { m = holds [ "a" ]; });
      theItemThatHoldsIt = without [ "m" ] (lists [ "m" ] // { m = holds [ "a" ]; } // isOpen);
      theFiredGuardThatHoldsIt = without [ "r" ] (
        lists [ "r" ] // { r = guard on (holds [ "a" ]); } // isOpen
      );
      oneOfTwo = without [ "r" ] (
        behindOpen [ "a" ]
        // lists [
          "r"
          "s"
        ]
        // {
          s = guard open (holds [ "a" ]);
        }
      );
    };
    expected = {
      itself = absent;
      theGuardBeforeIt = absent;
      theRoleBetween = absent;
      theItemThatHoldsIt = absent;
      theFiredGuardThatHoldsIt = absent;
      oneOfTwo = refused;
    };
  };

  # "`a` if not something undecided" is undecided too, never "no".
  flake.tests.undecided-reaches.test-the-opposite-of-undecided-is-undecided =
    let
      defs = lists [ "r" ] // {
        r = guard (pred.not open) (holds [ "a" ]);
      };
    in
    {
      expr = {
        reader = answers defs;
        tableOnly = tableOnly defs;
      };
      expected = {
        reader = refused;
        tableOnly = absent;
      };
    };

  # CONTROL: a decided condition is published nowhere here, and both readers agree on it.
  flake.tests.undecided-reaches.test-what-is-decided-is-not-named =
    let
      row = defs: {
        reader = answers defs;
        table = tableOnly defs;
        inherit ((run { inherit defs; }).g.undecided) items behind;
        atRoots = (run { inherit defs; }).g.undecided.roots.aspects;
      };
      when = cond: { a = guard cond (marked "a"); };
      user = pred.has "user";
      nothing = {
        items = { };
        behind = { };
        atRoots = [ ];
      };
    in
    {
      expr = {
        fires = row (lists [ "a" ] // when on);
        off = row (lists [ "a" ] // when off);
        # decided inside each user's instance, never at the host
        forEachUser = row (lists [ "r" ] // { r = guard user (holds [ "a" ]); } // when user);
      };
      expected = {
        fires = nothing // {
          reader = present;
          table = present;
        };
        forEachUser = nothing // {
          reader = present;
          table = present;
        };
        off = nothing // {
          reader = absent;
          table = absent;
        };
      };
    };

  # A guard written on a plain aspect that only a user's instance reaches: which user it is for is open,
  # and the order refuses it. CONTROL: listed by the host too, it is decided there.
  flake.tests.undecided-reaches.test-a-guard-with-an-open-binding-is-named =
    let
      defs = {
        p = holds [ (guard on (holds [ "a" ])) ];
        r = guard (pred.has "user") (holds [ "p" ]);
      };
    in
    {
      expr = {
        underAUser = answers (lists [ "r" ] // defs);
        listedToo = answers (
          lists [
            "r"
            "p"
          ]
          // defs
        );
      };
      expected = {
        underAUser = refused;
        listedToo = present;
      };
    };

  # The record's own roots and successors lead to every item and to nothing else, also where a node
  # keeps two differing copies of one named value; and only items that hold an undecided reach have a row.
  flake.tests.undecided-reaches.test-the-decided-edges-lead-to-every-item = {
    expr =
      map
        (
          defs:
          let
            r = run { inherit defs; };
            inherit (r.g) undecided items;
          in
          {
            all =
              builtins.sort builtins.lessThan (
                closure undecided.roots.successors (k: (undecided.items.${k} or items.${k}).successors)
              ) == builtins.attrNames items;
            rows = map (aspectOf r) (builtins.attrNames undecided.items);
          }
        )
        [
          (lists [ "a" ] // isOpen)
          (lists [ "r" ] // { r = guard on (holds [ "a" ]); } // isOpen)
          (
            lists [
              "a"
              "x"
              "y"
            ]
            // {
              x = guard on (holds [ (marked "one" // { name = "tape"; }) ]);
              y = guard on (holds [ (marked "two" // { name = "tape"; }) ]);
            }
            // isOpen
          )
        ];
    expected = [
      {
        all = true;
        rows = [ "n" ];
      }
      {
        all = true;
        rows = [ "r" ];
      }
      {
        all = true;
        rows = [ "n" ];
      }
    ];
  };
}
