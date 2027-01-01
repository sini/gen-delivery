# THE PUBLISHED DELIVERY RELATION (`project(...).contentGraph.<node>`) AND THE REQUESTED ORDER
# (`project { order = "preorder"; }`), den-hoag-zln6g stage 1.
#
# The record is the graph both orders walk: roots, successors and each item's attribution (`eid`,
# `oid`) and content (`entry`) on one table. A consumer reads content from `entry`, never by resolving
# an id; the three item-domain cells below each hold that against OWNER-ONLY attribution (every item's
# `eid` and `entry` replaced by its contributing instance's), evaluated on every run as the cell's
# red arm, which must fail each assertion on its own. Keys, successors and class outputs are the
# plant's unchanged, so only attribution can red it.
{
  aspects,
  doorOver,
  genDelivery,
  genMerge,
  ...
}:
let
  t = genMerge.types;
  F = import ../cuts-fixture.nix {
    inherit
      aspects
      doorOver
      genDelivery
      genMerge
      ;
  };
  inherit (aspects) guard pred;
  cnf = {
    keySemantics = {
      nixos.category = "class";
      q.category = "channel";
      hostOnly.category = "channel";
    };
    nodeKinds = {
      host = true;
      user = true;
    };
  };
  marked = n: { nixos.marks = [ n ]; };
  src = n: "entity:${builtins.hashString "sha256" n}";
  rec0 = parent: key: x: {
    inherit parent key;
    identity = src x;
    marked = false;
    bindings = { };
  };
  # Host `n` (host `a`, users `u1` and `u2`) and the unrelated host `o` (host `b`, no users), each
  # reading its own member list.
  run =
    {
      mods,
      n,
      o ? [ ],
      opts ? { },
      # Whether the relation is minted for `o` too; without it, `o` is read on the static path.
      oInRelation ? true,
      config ? cnf,
    }:
    let
      values =
        (genMerge.evalModuleTree { } (
          [
            ((aspects.mkAspectSchema config).mkAspectModule { })
            {
              options.hosts = genMerge.mkOption {
                type = t.attrsOf t.raw;
                default = { };
              };
            }
          ]
          ++ mods
          ++ [
            {
              hosts.n.aspects = n;
              hosts.o.aspects = o;
            }
          ]
        )).config;
      instances =
        aspects.instancesFor config values.aspects
          {
            suppliers = {
              ${src "a"}.host = "v-a";
              ${src "b"}.host = "v-b";
              ${src "u1"}.user = "v-u1";
              ${src "u2"}.user = "v-u2";
            };
            containment = {
              a = rec0 null "host" "a";
              b = rec0 null "host" "b";
              u1 = rec0 "a" "user" "u1";
              u2 = rec0 "a" "user" "u2";
            };
            cuts = { };
          }
          (
            {
              n = {
                members = n;
                sources.host = src "a";
              };
            }
            // (
              if oInRelation then
                {
                  o = {
                    members = o;
                    sources.host = src "b";
                  };
                }
              else
                { }
            )
          );
    in
    {
      inherit values instances;
      p = genDelivery.project (
        {
          selectNodes = v: v.hosts;
          inherit instances;
        }
        // opts
      ) config values;
    };
  # The plant: every item's element and entry become its contributing instance's. Keys and
  # successors are untouched.
  ownerOnly =
    g:
    g
    // {
      items = builtins.mapAttrs (
        _: it:
        it
        // {
          eid = it.oid;
          entry = g.items.${builtins.toJSON [ it.oid ]}.entry;
        }
      ) g.items;
    };
  # A consumer's reads over the record, written against its contract only: a pruned first-occurrence
  # walk from any roots, and the channel `q` read from each item's entry.
  preorderFrom =
    g: roots: prune:
    let
      go =
        seen: ks:
        builtins.foldl'
          (
            acc: k:
            if acc.seen ? ${k} || prune k then
              acc
            else
              let
                r = go (acc.seen // { ${k} = true; }) g.items.${k}.successors;
              in
              {
                seen = r.seen;
                out = acc.out ++ [ k ] ++ r.out;
              }
          )
          {
            inherit seen;
            out = [ ];
          }
          ks;
    in
    (go { } roots).out;
  # A channel declared and unset reads `null`.
  qIn = e: if (e.q or null) == null then [ ] else e.q;
  qOf = g: k: qIn g.items.${k}.entry;
  contributions =
    g: ks:
    builtins.concatMap (
      k:
      map (v: {
        inherit v;
        inherit (g.items.${k}) eid oid;
      }) (qOf g k)
    ) ks;
  # The one item whose element is `eid`'s; the cells name items by attribution, never by key.
  keyOfEid =
    g: eid: builtins.head (builtins.filter (k: g.items.${k}.eid == eid) (builtins.attrNames g.items));

  # ── CELL 1: A STATIC INLINE ANONYMOUS CHANNEL ──
  # Host `h` carries no `q`; its anonymous inline declaration carries `q = [ "inline" ]`.
  inline = run {
    n = [ "h" ];
    mods = [
      {
        aspects.h = marked "h" // {
          includes = [
            {
              q = [ "inline" ];
              nixos.marks = [ "anon" ];
            }
          ];
        };
      }
    ];
  };
  cell1 =
    g:
    let
      all = preorderFrom g g.roots (_: false);
      cs = contributions g all;
      c = builtins.head cs;
      hostId = g.items.${builtins.head g.roots}.eid;
    in
    {
      count = builtins.length cs;
      value = if cs == [ ] then null else c.v;
      ownElement = cs != [ ] && c.eid != hostId && c.eid != null;
      hostOccurrence = cs != [ ] && c.oid == hostId;
    };

  # ── CELL 2: PRUNING AT A USER-BOUND INSTANCE ──
  # The host member `h` holds an unbound inline sibling emitting `keep` and a placed `{ user }`
  # guard whose inline descendant emits `member`. A host-only poison sits below the cut. The host
  # block walks from the roots and never descends an instance whose instance binds `user`; each
  # member block walks from one bound instance.
  pruned = run {
    n = [ "h" ];
    mods = [
      {
        aspects.h = marked "h" // {
          includes = [
            { q = [ "keep" ]; }
            (guard (pred.has "user") {
              includes = [
                { q = [ "member" ]; }
                "poison"
              ];
            })
          ];
        };
        aspects.poison.hostOnly = [ (throw "POISON: the host block descended a user-bound instance") ];
      }
    ];
  };
  boundToUser =
    r: g: k:
    let
      v = r.instances.vertices.${g.items.${k}.oid} or null;
    in
    v != null && (v.formals or { }) ? user;
  hostOnlyOf =
    g: k:
    let
      v = g.items.${k}.entry.hostOnly or null;
    in
    if v == null then [ ] else v;
  # `cut = false` is the cut-bypass plant: the host block then descends the bound instances.
  cell2 =
    r: g: cut:
    let
      hostBlock = preorderFrom g g.roots (if cut then boundToUser r g else _: false);
      bound = builtins.filter (k: boundToUser r g k && g.items.${k}.eid == g.items.${k}.oid) (
        builtins.attrNames g.items
      );
      memberBlock = k: map (c: c.v) (contributions g (preorderFrom g [ k ] (_: false)));
      poisonKey = keyOfEid g "poison";
    in
    {
      # The host block reads every channel of every item it visits, the poison's included.
      host = map (c: c.v) (contributions g hostBlock) ++ builtins.concatMap (hostOnlyOf g) hostBlock;
      members = map memberBlock bound;
      # The poison is live: an item of the relation, reached from each bound instance.
      poisonLive = map (k: builtins.elem poisonKey (preorderFrom g [ k ] (_: false))) bound;
    };
  bypassReds =
    let
      v = builtins.tryEval (builtins.deepSeq (cell2 pruned pruned.p.contentGraph.n false).host null);
    in
    !v.success;

  # ── CELL 3: REALIZED THROUGH AN APPLIED BODY'S INLINE POSITION ──
  # A reached `{ host }` instance carries no class or channel itself; its body's inline position
  # carries the sole nonempty channel. `realizedAt` reads entries over the instance's subgraph.
  realized =
    body:
    run {
      n = [ "h" ];
      o = [ "z" ];
      mods = [
        {
          aspects.h = marked "h" // {
            includes = [ "e" ];
          };
          aspects.e = guard (pred.has "host") { includes = [ body ]; };
          aspects.z = marked "z";
        }
      ];
    };
  realizedAt = g: k: builtins.any (j: qOf g j != [ ]) (preorderFrom g [ k ] (_: false));
  instanceKeys =
    r: g:
    builtins.filter (k: r.instances.vertices ? ${g.items.${k}.eid or ""}) (builtins.attrNames g.items);
  cell3 =
    r: g:
    let
      ks = instanceKeys r g;
      k = builtins.head ks;
      bodyItems = builtins.filter (j: j != k) (preorderFrom g [ k ] (_: false));
    in
    {
      instances = builtins.length ks;
      realized = ks != [ ] && realizedAt g k;
      # The body position is read from its entry alone: its element is no registry entry.
      bodyEntry = map (qOf g) bodyItems;
      bodyInRegistry = builtins.any (j: r.p.aspects ? ${toString g.items.${j}.eid}) bodyItems;
      # The unrelated host reaches no realizing item.
      unrelated =
        let
          o = r.p.contentGraph.o;
        in
        builtins.any (j: qOf o j != [ ]) (preorderFrom o o.roots (_: false));
    };

  # ── ORDER AND STABILITY ──
  # Roots [ A B ], A → C → D, B → D, all contributing. `names` renames the four aspects, `decl`
  # gives their declaration module order; the result is translated back through `names`.
  toy =
    {
      names ? {
        A = "A";
        B = "B";
        C = "C";
        D = "D";
      },
      roots ? [
        "A"
        "B"
      ],
      reversed ? false,
      opts ? { },
    }:
    let
      back = builtins.listToAttrs (
        map (k: {
          name = names.${k};
          value = k;
        }) (builtins.attrNames names)
      );
      decl = {
        A = {
          aspects.${names.A} = marked "A" // {
            includes = [ names.C ];
          };
        };
        B = {
          aspects.${names.B} = marked "B" // {
            includes = [ names.D ];
          };
        };
        C = {
          aspects.${names.C} = marked "C" // {
            includes = [ names.D ];
          };
        };
        D = {
          aspects.${names.D} = marked "D";
        };
      };
      order = [
        "A"
        "B"
        "C"
        "D"
      ];
      r = run {
        n = map (k: names.${k}) roots;
        mods = map (k: decl.${k}) (
          if reversed then builtins.genList (i: builtins.elemAt order (3 - i)) 4 else order
        );
        inherit opts;
      };
      g = r.p.contentGraph.n;
      nameOfKey = k: back.${g.items.${k}.eid};
      sequence = map (e: back.${e}) r.p.nodes.n.elementIds.nixos;
    in
    {
      inherit sequence;
      graph = g;
      # The payload and instance lists align with the element list, item for item.
      aligned =
        map marksOfModule r.p.nodes.n.classes.nixos == sequence
        && map (e: back.${e}) r.p.instanceIds.n.nixos == sequence;
      roots = map nameOfKey g.roots;
      successors = builtins.listToAttrs (
        map (k: {
          name = nameOfKey k;
          value = map nameOfKey g.items.${k}.successors;
        }) (builtins.attrNames g.items)
      );
      owners = builtins.listToAttrs (
        map (k: {
          name = nameOfKey k;
          value = back.${g.items.${k}.oid};
        }) (builtins.attrNames g.items)
      );
      # A consumer's walk over the record, in the requested order, is the producer's element list.
      walked = map nameOfKey (preorderFrom g g.roots (_: false));
    };
  marksOfModule =
    m:
    builtins.head
      (genMerge.evalModuleTree { } [
        { freeformType = t.lazyAttrsOf t.anything; }
        m
      ]).config.marks;
  lexReversed = {
    A = "zd";
    B = "zc";
    C = "zb";
    D = "za";
  };
  disciplines = args: {
    default = (toy args).sequence;
    shortlex = (toy (args // { opts.order = "shortlex"; })).sequence;
    preorder = (toy (args // { opts.order = "preorder"; })).sequence;
  };
  stable = {
    default = [
      "A"
      "B"
      "C"
      "D"
    ];
    shortlex = [
      "A"
      "B"
      "C"
      "D"
    ];
    preorder = [
      "A"
      "C"
      "D"
      "B"
    ];
  };
  # Every record field the toy publishes, under one discipline, translated back through `names`.
  wholeToy =
    args:
    builtins.removeAttrs (toy args) [
      "walked"
      "graph"
    ];
  # Two equal inline literals under one host: equal payload, distinct items.
  twins =
    opts:
    let
      r = run {
        n = [ "h" ];
        mods = [
          {
            aspects.h = marked "h" // {
              includes = [
                (marked "same")
                (marked "same")
              ];
            };
          }
        ];
        inherit opts;
      };
    in
    {
      delivered = map marksOfModule r.p.nodes.n.classes.nixos;
      items = builtins.length (builtins.attrNames r.p.contentGraph.n.items);
    };
  # A poisoned entry and a poisoned second receiver: `o`'s member does not exist, so `o` refuses
  # wherever it is read.
  lazyRun = run {
    n = [ "h" ];
    o = [ "nope" ];
    oInRelation = false;
    mods = [
      {
        aspects.h = marked "h" // {
          includes = [ "k" ];
          hostOnly = [ (throw "ENTRY-FORCED") ];
        };
        aspects.k = marked "k";
      }
    ];
  };
  forces = e: !(builtins.tryEval (builtins.deepSeq e null)).success;
  domainOf = g: {
    items = builtins.sort (a: b: a < b) (builtins.attrNames g.items);
    reached = builtins.sort (a: b: a < b) (preorderFrom g g.roots (_: false));
  };
  sameDomain =
    g:
    let
      d = domainOf g;
    in
    d.items == d.reached && d.items != [ ];
in
{
  flake.tests.content-graph = {
    test-a-list-can-ask-another-receiver-before-delivery =
      let
        observe =
          present: lands:
          let
            r = run {
              n = [ "north" ];
              o = [ "south" ];
              mods = [
                {
                  aspects = {
                    north.includes = if present then [ "reader" ] else [ ];
                    reader = guard (pred.has "user") { includes = [ "probe" ]; };
                    probe = if lands then marked "probe" else { description = "probe"; };
                    south.includes = if found then [ "marker" ] else [ ];
                    marker = marked "yes";
                  };
                }
              ];
            };
            found = builtins.any (i: i.eid == "probe") (builtins.attrValues r.p.membershipGraph.n.items);
          in
          map marksOfModule (r.p.nodes.o.classes.nixos or [ ]);
      in
      {
        expr = [
          (observe true true)
          (observe true false)
          (observe false false)
        ];
        expected = [
          [ "yes" ]
          [ "yes" ]
          [ ]
        ];
      };
    test-pending-keeps-content-identities =
      let
        r = run {
          config = removeAttrs cnf [ "nodeKinds" ];
          n = [ "x" ];
          mods = [
            {
              aspects = {
                x = guard (pred.has "gpu") { includes = [ "y" ]; };
                y.includes = [
                  { description = "inner"; }
                  {
                    name = "nv";
                    description = "named";
                  }
                  "z"
                ];
                z.description = "z";
              };
            }
          ];
        };
        behind = r.p.membershipGraph.n.undecided.behind;
        names = behind.y.aspects;
      in
      {
        expr = [
          (builtins.length names)
          (builtins.elem "z" names)
          (builtins.all (id: behind.${id}.aspects == [ ]) names)
          (builtins.length (builtins.attrNames behind))
        ];
        expected = [
          3
          true
          true
          5
        ];
      };
    test-rooted-copies-use-the-full-element-and-owner-ids =
      let
        record = x: {
          name = "outer";
          includes = [
            {
              name = "middle";
              includes = [
                {
                  name = "inner";
                  nixos.marks = [ x ];
                }
              ];
            }
          ];
        };
        check =
          x: y:
          let
            r = run {
              n = [ "north" ];
              mods = [
                {
                  aspects.north.includes = [
                    (record x)
                    (record y)
                  ];
                }
              ];
            };
            g = r.p.membershipGraph.n;
            actual = map (i: [
              i.eid
              i.oid
            ]) (builtins.filter (i: i.successors == [ ]) (builtins.attrValues g.items));
            ids = r.p.nodes.n.elementIds.nixos;
            full = builtins.genList (i: [
              (builtins.elemAt ids i)
              (builtins.elemAt r.p.instanceIds.n.nixos i)
            ]) (builtins.length ids);
            sorted = xs: builtins.sort builtins.lessThan (map builtins.toJSON xs);
          in
          actual != [ ] && sorted actual == sorted full;
      in
      {
        expr = [
          (check "a" "b")
          (check 1 1.0)
          (check 0.0 (-0.0))
          (check 9007199254740992 9007199254740993)
        ];
        expected = [
          true
          true
          true
          true
        ];
      };
    test-rooted-successors-before-canonical-copy-ids =
      let
        r = run {
          n = [ "north" ];
          o = [ "south" ];
          mods = [
            {
              aspects.north.includes = [
                ({ name = "inner"; } // marked "one")
                ({ name = "inner"; } // marked "two")
              ];
              aspects.south.includes = throw "unrelated list";
            }
          ];
        };
        g = r.p.membershipGraph.n;
        force = f: (builtins.tryEval (builtins.deepSeq (builtins.mapAttrs (_: f) g.items) true)).success;
      in
      {
        expr = [
          (force (i: i.successors))
          (force (i: i.eid))
        ];
        expected = [
          true
          false
        ];
      };
    test-class-delivery-does-not-open-the-membership-row =
      let
        r = run {
          n = [ "north" ];
          mods = [ { aspects.north = marked "here"; } ];
        };
        p = genDelivery.project {
          selectNodes = v: v.hosts;
          instances = r.instances // {
            byNode.n = throw "membership";
          };
        } cnf r.values;
      in
      {
        expr = builtins.deepSeq p.contentGraph.n.roots (map marksOfModule p.nodes.n.classes.nixos);
        expected = [ "here" ];
      };
    # ── THE RECORD ──
    # The domain is the reachable set: every item, and only items, reached from the roots, over static,
    # anonymous, instance and applied-body content.
    test-the-record-domain-is-the-reachable-item-set = {
      expr = map sameDomain [
        inline.p.contentGraph.n
        pruned.p.contentGraph.n
        (realized { q = [ "x" ]; }).p.contentGraph.n
        (toy { }).graph
      ];
      expected = [
        true
        true
        true
        true
      ];
    };
    # Reading roots and successors forces no entry and no other node. CONTROLS: the entry, and the
    # second receiver's roots, do refuse when read.
    test-roots-and-successors-force-no-entry-and-no-other-node = {
      expr =
        let
          g = lazyRun.p.contentGraph.n;
        in
        {
          shape = forces {
            inherit (g) roots;
            s = builtins.mapAttrs (_: it: it.successors) g.items;
          };
          entry = forces (builtins.mapAttrs (_: it: it.entry.hostOnly or null) g.items);
          other = forces lazyRun.p.contentGraph.o.roots;
        };
      expected = {
        shape = false;
        entry = true;
        other = true;
      };
    };

    # ── THE THREE ITEM-DOMAIN DISCRIMINATORS, each against owner-only attribution ──
    test-a-static-inline-anonymous-channel-is-its-own-contribution = {
      expr = {
        record = cell1 inline.p.contentGraph.n;
        ownerOnly = cell1 (ownerOnly inline.p.contentGraph.n);
      };
      expected = {
        record = {
          count = 1;
          value = "inline";
          ownElement = true;
          hostOccurrence = true;
        };
        ownerOnly = {
          count = 0;
          value = null;
          ownElement = false;
          hostOccurrence = false;
        };
      };
    };
    test-a-user-bound-instance-is-pruned-from-the-host-block = {
      expr = {
        record = cell2 pruned pruned.p.contentGraph.n true;
        ownerOnly = (cell2 pruned (ownerOnly pruned.p.contentGraph.n) true).host;
        inherit bypassReds;
      };
      expected = {
        record = {
          host = [ "keep" ];
          members = [
            [ "member" ]
            [ "member" ]
          ];
          poisonLive = [
            true
            true
          ];
        };
        ownerOnly = [ ];
        bypassReds = true;
      };
    };
    test-realized-through-an-applied-body-inline-position = {
      expr = {
        record = cell3 (realized { q = [ "x" ]; }) (realized { q = [ "x" ]; }).p.contentGraph.n;
        removed = (cell3 (realized (marked "m")) (realized (marked "m")).p.contentGraph.n).realized;
        ownerOnly =
          (cell3 (realized { q = [ "x" ]; }) (ownerOnly (realized { q = [ "x" ]; }).p.contentGraph.n))
          .realized;
      };
      expected = {
        record = {
          instances = 1;
          realized = true;
          bodyEntry = [ [ "x" ] ];
          bodyInRegistry = false;
          unrelated = false;
        };
        removed = false;
        ownerOnly = false;
      };
    };

    # ── ORDER AND STABILITY ──
    # Roots [ A B ], A → C → D, B → D: declared order A B C D, requested A C D B; repeated D once.
    test-the-two-disciplines-over-one-relation = {
      expr = disciplines { };
      expected = stable;
    };
    test-the-sequences-are-aligned-and-the-record-is-walked-in-the-requested-order = {
      expr = {
        default = {
          inherit (toy { })
            aligned
            roots
            successors
            owners
            ;
        };
        preorder = {
          inherit (toy { opts.order = "preorder"; }) aligned walked sequence;
        };
      };
      expected = {
        default = {
          aligned = true;
          roots = [
            "A"
            "B"
          ];
          successors = {
            A = [ "C" ];
            B = [ "D" ];
            C = [ "D" ];
            D = [ ];
          };
          owners = {
            A = "A";
            B = "B";
            C = "C";
            D = "D";
          };
        };
        preorder = {
          aligned = true;
          walked = stable.preorder;
          sequence = stable.preorder;
        };
      };
    };
    # Presentation permutations at fixed authored lists: reversed declaration order, and a naming
    # bijection that reverses lexical order (so the table enumerates in reverse). Every published field,
    # translated back, is unchanged under every discipline.
    test-the-order-is-stable-under-presentation-permutations = {
      expr = {
        reversed = disciplines { reversed = true; };
        renamed = disciplines { names = lexReversed; };
        record =
          map
            (opts: [
              (
                wholeToy { inherit opts; } == wholeToy {
                  inherit opts;
                  reversed = true;
                }
              )
              (
                wholeToy { inherit opts; } == wholeToy {
                  inherit opts;
                  names = lexReversed;
                }
              )
            ])
            [
              { }
              { order = "shortlex"; }
              { order = "preorder"; }
            ];
      };
      expected = {
        reversed = stable;
        renamed = stable;
        record = [
          [
            true
            true
          ]
          [
            true
            true
          ]
          [
            true
            true
          ]
        ];
      };
    };
    # LIVE CONTROL: swapping the authored roots changes both sequences.
    test-swapped-roots-change-both-sequences = {
      expr = disciplines {
        roots = [
          "B"
          "A"
        ];
      };
      expected = {
        default = [
          "B"
          "A"
          "D"
          "C"
        ];
        shortlex = [
          "B"
          "A"
          "D"
          "C"
        ];
        preorder = [
          "B"
          "D"
          "A"
          "C"
        ];
      };
    };
    # A user's definition of `x` forces the class value, so the host's definition delivers none there, and the graph
    # holds none either, whoever lists `x`: each row is one text where the graph, `project` and `realize` agree. What
    # the host's definition lists is content of its own, and stays.
    test-a-class-value-that-lost-is-in-no-entry = {
      expr =
        let
          at =
            members: a:
            F.has (F.run {
              scopes.h = members;
              defs = [
                {
                  i = F.m "i";
                  x = guard (pred.has "user") { T = genMerge.mkForce { marks = [ "won" ]; }; };
                }
              ];
              fns = {
                inherit a;
                x = { host, ... }: F.m "lost" // F.inc [ "i" ];
              };
            }) "h";
        in
        {
          host = at [ "x" ] ({ user, ... }: { });
          ann = at [ "a" ] ({ user, ... }: F.inc (if user == "ann" then [ "x" ] else [ ]));
          both = at [ "a" ] ({ user, ... }: F.inc [ "x" ]);
        };
      expected = {
        host = "i won won";
        ann = "i won";
        both = "i won won";
      };
    };
    # Equal payload is not identity: two equal literals are two items, both delivered.
    test-equal-rank-distinct-items-both-survive = {
      expr = {
        default = twins { };
        preorder = twins { order = "preorder"; };
      };
      expected = {
        default = {
          delivered = [
            "h"
            "same"
            "same"
          ];
          items = 3;
        };
        preorder = {
          delivered = [
            "h"
            "same"
            "same"
          ];
          items = 3;
        };
      };
    };
  };
}
