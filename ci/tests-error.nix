# THE SECOND TEST OUTPUT — cells whose subject is an ERROR MESSAGE, and why they cannot live in
# `flake.tests`.
#
# THAT a construction refuses is a boolean and `tryEval` asserts it; those cells live in the suites.
# WHICH refusal fired is a claim about the message, and `tryEval` returns `{ success, value }` and
# DISCARDS the text — so a suite of booleans alone is equally satisfied by a construction with one
# refusal in it, and a reworded message regresses nothing any cell reads. nix-unit's `expectedError`
# is the assertion for that, and this is where it goes.
#
# ★ WHY A SECOND OUTPUT RATHER THAN A SECOND SUITE. The batch asserter behind `checks.default`
# evaluates `t.expr == t.expected` UNCONDITIONALLY and quantifies over `config.flake.tests` and
# nothing else, so a cell with no `expected` and a throwing `expr` CRASHES that gate rather than
# failing it. Hosting these on `flake.testsError` puts them outside that quantifier while keeping
# them live on the nix-unit path. The split is structural, not conventional: this file is not under
# ./tests, which is the whole of `testModules`.
#
#   nix-unit --flake ./ci#tests        # the suites
#   nix-unit --flake ./ci#testsError   # these cells
#
# ★★ `expectedError.msg` IS SEARCHED, NOT WHOLE-MATCHED, so a pattern naming a PREFIX of the message
# passes against a message that says something else after it — which would make these cells agree
# with the very rewording they exist to catch. Every pattern below is anchored at both ends and
# built by ESCAPING THE LITERAL TEXT rather than by hand.
{
  genDelivery,
  genDeliveryWith,
  withAspects,
  scope,
  lib,
  aspects,
  doorOver,
  genMerge,
  genSchema,
  term,
  prelude,
  ...
}:
let
  exactly = msg: "^" + lib.escapeRegex msg + "$";
  # gen-prelude's refusal text, composed with this library's own literal door, field and accepted
  # set: every assertion kept, none of gen-prelude's wording copied.
  inherit (prelude) refusals;
  fx = import ./parametric-fixture.nix {
    inherit
      genDelivery
      aspects
      genMerge
      term
      ;
  };

  # Held as one binding because the text is long enough that inlining it beside the `exactly` call
  # invites a `+` that binds looser than the application and silently anchors only its first term.
  missingCategorySource =
    "gen-delivery: project: no category source — `cnf` is required and has no default. "
    + "The realization predicate reads the key-category declaration; with none it could only fall "
    + "back to a structural shape test.";

  noNodeSelector =
    "gen-delivery: project: no node selector — `selectNodes` is required and has no default. It "
    + "names WHICH resolved attrset of the caller's values holds the node instances.";

  duplicateLayer =
    "gen-delivery: realize: layerOrder repeats contribution layer(s) projection — a sequence with "
    + "duplicates is not an order, and the LAST occurrence would decide, silently inverting the "
    + "declared precedence";

  notClassMajor =
    c:
    "gen-delivery: realize: extraModules.${c} is not an attrset — extraModules is CLASS-MAJOR, "
    + "{ <class>.<node> = [ module ]; }";

  noDeclaredContent =
    "gen-delivery: realize: extraModules.a.m addresses a node with no declared a content — a delivery "
    + "class realizes only on declared content, so a does not realize there and the extras would be dropped";

  # one host whose function writes two copies of one value, each with a leaf that aborts when compared
  comparing =
    program:
    let
      F = import ./cuts-fixture.nix {
        inherit
          aspects
          doorOver
          genDelivery
          genMerge
          ;
      };
      # one function both copies hold, so the comparison goes on past it to the leaf
      shared = x: x;
      unreadable =
        extra:
        {
          name = "p";
          T = {
            marks = [ "p" ];
            a = shared;
            big = [ (abort "gen-delivery test: the leaf was compared") ];
          };
        }
        // extra;
    in
    F.run {
      scopes.h = [ "f" ];
      fns.f = { host, ... }: F.inc (program F unreadable);
      defs = [ { x0 = F.m "x0"; } ];
    };
  comparisonFails = comparing (
    _: p: [
      (p { })
      (p { })
    ]
  );
  # the first copy stands below what cuts `x0`, the second does not
  comparisonFailsUnderACut = comparing (
    F: p: [
      (F.cut [ "x0" ] // F.inc [ (p (F.inc [ "x0" ])) ])
      (p (F.inc [ "x0" ]))
    ]
  );

  # ── THE INCLUDE CLOSURE'S REFUSALS ── one tree per refusal, over a raw `hosts` attrset so a member
  # can be written as something other than a string. The expression forces the node's populated
  # classes, a query over the lists, which is where the closure is walked: every declared class is a
  # key, so the key set alone would walk it for none of them.
  closureProjected =
    members: mods:
    let
      cnf.keySemantics.nixos.category = "class";
      values =
        (genMerge.evalModuleTree { } (
          [
            ((aspects.mkAspectSchema cnf).mkAspectModule { })
            {
              options.hosts = genMerge.mkOption {
                type = genMerge.types.attrsOf genMerge.types.raw;
                default = { };
              };
            }
            { hosts.server.aspects = members; }
          ]
          ++ mods
        )).config;
    in
    genDelivery.project { selectNodes = v: v.hosts; } cnf values;
  closureClasses =
    members: mods:
    let
      cs = (closureProjected members mods).nodes.server.classes;
    in
    builtins.filter (c: cs.${c} != [ ]) (builtins.attrNames cs);
  # A context closure: gen-aspects refuses it upstream, naming the gen-rules
  # door, before delivery reads it. The parametric shape that still reaches delivery's own refusals is
  # a first-order guard, `hostGuard`.
  hostFn =
    { host, ... }:
    {
      nixos.marks = [ host.name ];
    };
  hostGuard = aspects.guard (aspects.pred.has "host") { nixos.marks = [ "host" ]; };
  # The same body behind a name nobody supplies.
  nobodyGuard = aspects.guard (aspects.pred.has "nobody") { nixos.marks = [ "nobody" ]; };
  # A guard placed at an include position is an anonymous parametric node (den-hoag-42j86), so the
  # shape that still reaches delivery's own sealed-include refusal at a static position is a guard
  # CARRIER placed by value: `place` writes `s`'s value (an attrset part beside a guard part) where
  # the cell puts it.
  # A tree of `a` over two hosts, `box` supplying `host` and `bare` none, with gen-aspects' relation
  # handed to `project`; the cell forces `node`'s nixos content and expects `msg`.
  placedRun =
    {
      open ? false,
    }:
    mods: node: msg:
    let
      cnf = {
        keySemantics.nixos.category = "class";
      }
      // lib.optionalAttrs (!open) { nodeKinds.host = true; };
      src = n: "entity:${builtins.hashString "sha256" n}";
      values =
        (genMerge.evalModuleTree { } (
          [
            ((aspects.mkAspectSchema cnf).mkAspectModule { })
            {
              options.hosts = genMerge.mkOption {
                type = genMerge.types.attrsOf genMerge.types.raw;
                default = { };
              };
            }
            {
              hosts.box.aspects = [ "a" ];
              hosts.bare.aspects = [ "a" ];
            }
          ]
          ++ mods
        )).config;
      instances =
        aspects.instancesFor cnf values.aspects
          {
            suppliers.${src "box"}.host = "hbox";
            containment = { };
            cuts = { };
          }
          {
            box = {
              sources.host = src "box";
              members = [ "a" ];
            };
            bare = {
              sources = { };
              members = [ "a" ];
            };
          };
    in
    {
      expr =
        builtins.deepSeq
          (genDelivery.project {
            selectNodes = v: v.hosts;
            inherit instances;
          } cnf values).nodes.${node}.classes.nixos
          null;
      expectedError.msg = exactly msg;
    };
  # A host `h` that lists one aspect under the OPEN world, where nobody supplies `nobody`, and a relation that
  # says why a reach is undecided (gen-aspects `undecided`). `where`: the reasons, given the instance `h` reaches.
  # `outer` holds the undecided `low`; `holder` holds an element that is neither a reference nor content.
  # `read` asks the projection: what `h` receives, or the same steps in its membership graph.
  received = p: p.nodes.h.classes;
  stepsOf =
    p:
    let
      g = p.membershipGraph.h;
    in
    map (k: (g.itemAt k).successors) g.roots;
  saidBy =
    read: member: where:
    let
      inherit (aspects) guard pred;
      cnf.keySemantics.nixos.category = "class";
      source = "entity:${builtins.hashString "sha256" "h"}";
      values =
        (genMerge.evalModuleTree { } [
          ((aspects.mkAspectSchema cnf).mkAspectModule { })
          {
            aspects = {
              low = guard (pred.has "nobody") { nixos.marks = [ "low" ]; };
              outer = guard (pred.has "host") { includes = [ "low" ]; };
              holder = guard (pred.has "host") { includes = [ (term.readCtx "host" [ ]) ]; };
            };
          }
        ]).config;
      relation =
        aspects.instancesFor cnf values.aspects
          {
            suppliers.${source}.host = 1;
            containment.h = {
              parent = null;
              key = "host";
              identity = source;
              marked = false;
              bindings = { };
            };
            cuts = { };
          }
          {
            h = {
              members = [ member ];
              sources.host = source;
            };
          };
      reached = builtins.head (builtins.attrNames relation.instantiates);
      why = {
        reaches = { };
        nestedAt = { };
      }
      // where reached;
      instances = relation // {
        undecided = builtins.mapAttrs (_: h: { inherit h; }) why;
        byNode.h = relation.byNode.h // {
          undecided = why;
        };
      };
    in
    {
      expr = builtins.deepSeq (read (
        genDelivery.project {
          selectNodes = _: { h.aspects = [ member ]; };
          inherit instances;
        } cnf values
      )) null;
      expectedError.msg = exactly "WHY";
    };
  # A host `h` with the user `ann`, who has an `env`, under the OPEN world. Two guards hold an equal copy
  # of `nv`, whose part `e` needs `env` or `nobody`, which nobody supplies: the guard named `able` runs where
  # a user has a `pet`, so its instance decides `e` before the second name is read; the one named `unable`
  # runs for a user alone, so its instance cannot. The cell
  # expects the undecided door inside the instance of `unable`, whatever the two are called.
  undecidedRepeat =
    { able, unable }:
    let
      inherit (aspects) guard pred;
      cnf.keySemantics.nixos.category = "class";
      src = n: "entity:${builtins.hashString "sha256" n}";
      copy = {
        name = "nv";
        nixos.marks = [ "nv" ];
        includes = [ "e" ];
      };
      hosts.h.aspects = [ "g" ];
      values =
        (genMerge.evalModuleTree { } [
          ((aspects.mkAspectSchema cnf).mkAspectModule { })
          {
            aspects = {
              g.includes = [
                able
                unable
              ];
              e = guard (pred.any [
                (pred.has "pet")
                (pred.has "nobody")
              ]) { nixos.marks = [ "e" ]; };
              ${able} = guard (pred.all [
                (pred.has "user")
                (pred.has "pet")
              ]) { includes = [ copy ]; };
              ${unable} = guard (pred.has "user") { includes = [ copy ]; };
            };
          }
        ]).config;
      instances =
        aspects.instancesFor cnf values.aspects
          {
            suppliers = {
              ${src "h"}.host = "h";
              ${src "ann"}.user = "ann";
              ${src "rex"}.pet = "rex";
            };
            containment = {
              h = {
                parent = null;
                key = "host";
                identity = src "h";
                marked = false;
                bindings = { };
              };
              ann = {
                parent = "h";
                key = "user";
                identity = src "ann";
                marked = false;
                bindings = { };
              };
              rex = {
                parent = "ann";
                key = "pet";
                identity = src "rex";
                marked = false;
                bindings = { };
              };
            };
            cuts = { };
          }
          {
            h = {
              sources.host = src "h";
              members = hosts.h.aspects;
            };
          };
    in
    {
      expr =
        builtins.deepSeq
          (genDelivery.project {
            selectNodes = _: hosts;
            inherit instances;
          } cnf values).nodes.h.classes.nixos
          null;
      expectedError.msg = exactly (
        undecidedOver [
          "pet"
          "nobody"
        ] "h" "e" (builtins.head instances.reaches.h.${unable})
      );
    };
  # A two-member host (den-hoag-42j86 subset): `a` contains users `u1` and `u2`; `memPlaced` is a vertex
  # bound to `u1` that includes the plain `Pplaced`, which holds a placed `{ host, user }` guard; `P2`
  # puts one more plain hop between them.
  # `opts` extends `project`'s options; `read` takes the projection (default: the realized marks).
  twoUserRunWith =
    {
      opts ? { },
      read ? null,
    }:
    members:
    let
      cnf = {
        keySemantics.nixos.category = "class";
        nodeKinds = {
          host = true;
          user = true;
        };
      };
      hu = aspects.pred.all [
        (aspects.pred.has "host")
        (aspects.pred.has "user")
      ];
      only1 = aspects.pred.all [
        (aspects.pred.has "user")
        (aspects.pred.eq [ "user" ] "v-u1")
      ];
      mk = n: { nixos.marks = [ n ]; };
      src = n: "entity:${builtins.hashString "sha256" n}";
      rec0 = parent: key: x: {
        inherit parent key;
        identity = src x;
        marked = false;
        bindings = { };
      };
      values =
        (genMerge.evalModuleTree { } [
          ((aspects.mkAspectSchema cnf).mkAspectModule { })
          {
            options.hosts = genMerge.mkOption {
              type = genMerge.types.attrsOf genMerge.types.raw;
              default = { };
            };
          }
          {
            aspects.Pplaced = mk "Pplaced" // {
              includes = [ (aspects.guard hu (mk "Qplaced")) ];
            };
            aspects.P2 = mk "P2" // {
              includes = [ "Pplaced" ];
            };
            aspects.D = mk "D" // {
              includes = [ "Pplaced" ];
            };
            aspects.memPlaced = aspects.guard only1 (mk "memPlaced" // { includes = [ "Pplaced" ]; });
            aspects.memPlaced2 = aspects.guard only1 (mk "memPlaced2" // { includes = [ "P2" ]; });
            hosts.n.aspects = members;
          }
        ]).config;
      instances =
        aspects.instancesFor cnf values.aspects
          {
            suppliers = {
              ${src "a"}.host = "v-a";
              ${src "u1"}.user = "v-u1";
              ${src "u2"}.user = "v-u2";
            };
            containment = {
              a = rec0 null "host" "a";
              u1 = rec0 "a" "user" "u1";
              u2 = rec0 "a" "user" "u2";
            };
            cuts = { };
          }
          {
            n = {
              inherit members;
              sources.host = src "a";
            };
          };
      p = genDelivery.project (
        {
          selectNodes = v: v.hosts;
          inherit instances;
        }
        // opts
      ) cnf values;
    in
    if read != null then
      read p
    else
      (genMerge.evalModuleTree { } (
        [ { freeformType = genMerge.types.lazyAttrsOf genMerge.types.anything; } ]
        ++ (p.nodes.n.classes.nixos or [ ])
      )).config.marks or [ ];
  carrierAt = place: [
    ({ config, ... }: { aspects.a.includes = place config.aspects.s; })
    { aspects.s.nixos.marks = [ "attr" ]; }
    { aspects.s = hostGuard; }
  ];
  # gen-aspects' bare-closure refusal at `loc`, the text a user meets for a context closure. It is the
  # one pattern in this file anchored at the START only: the text is gen-aspects', so these cells pin its
  # identifying sentence and the position they exist to check, and the guidance after it is gen-aspects'
  # to reword without reddening this repository.
  upstreamClosureRefusal =
    loc:
    "^"
    + lib.escapeRegex "gen-aspects: aspect `${loc}`: a context closure reached a gen-aspects-typed position. ";

  instancesShape = "gen-delivery: project: instances must be gen-aspects' instance relation { byNode; vertices; instantiates; reaches; nestedAt; declined = { reaches; nestedAt; }; containment; innermost; cut; }, each an attrset (`cut` is `null` when nothing is cut)";
  memberUnknown = "gen-delivery: project: node 'server' names aspect 'ghost' as a member, and no aspect has that key";
  memberNotIdentifier =
    "gen-delivery: project: node 'server' lists a member that is not an aspect identifier (a set); "
    + "a member is named by its aspect's key";
  foreignInclude =
    "gen-delivery: project: aspect 'a' includes at position 0 a reference into origin 'acme', which "
    + "this tree does not hold; project delivers only what it can reach, so federate the trees first";
  sealedInclude =
    position:
    "gen-delivery: project: aspect 'a' carries at include position ${position} an element that is "
    + "neither a reference to an aspect nor inline aspect content: a guard there is not a declared "
    + "aspect, so the instance relation can hold no instance of it (declare it as a named aspect and "
    + "include it by key), and any other value (a list, a number) is not an aspect";
  # Inside an anonymous declaration: the refusal names its node, then the aspect it was written in,
  # with the position path from that aspect.
  sealedInlineInclude =
    id: position:
    "gen-delivery: project: aspect '${id}', inline content of aspect 'a', carries at include position ${position} an element that is "
    + "neither a reference to an aspect nor inline aspect content: a guard there is not a declared "
    + "aspect, so the instance relation can hold no instance of it (declare it as a named aspect and "
    + "include it by key), and any other value (a list, a number) is not an aspect";
  noInstance =
    node: a: inst:
    "gen-delivery: project: node '${node}' reaches parametric aspect '${a}'"
    + (if inst == null then "" else " inside instance '${inst}'")
    + ", and the instance relation holds no instance of it there; project reads instances, it never mints them";
  undecided = undecidedOver [ "host" ];
  # `tests`: the coordinates the guard's condition tests.
  undecidedOver =
    tests: node: a: inst:
    "gen-delivery: project: node '${node}' reaches parametric aspect '${a}'"
    + (if inst == null then "" else " inside instance '${inst}'")
    + ", and the instance relation neither lists an instance of it there nor declined it: either the "
    + "relation never walked it there (it was minted over other members or another tree than project "
    + "reads), or its condition tests a coordinate that no entry of the relation's `suppliers` supplies"
    + "; it tests `${builtins.concatStringsSep "`, `" tests}`: correct a misspelt name, or supply the one left out";
  declinedNotList =
    scope: t:
    "gen-delivery: project: the instance relation's declined aspects at '${scope}' must be a list of aspect ids, got ${t}";
  # THE PROJECTION-PARITY DOOR's two arms. The first
  # names the least vertex in dispute; the second the first member reach that leaves the projection.
  parity =
    node: v: inQuery:
    "gen-delivery: project: node '${node}' "
    + (
      if inQuery then
        "reaches '${v}' through the instance relation's edges, and its declared include sites never reach it: the relation was minted over other members or another tree than project reads"
      else
        "delivers '${v}' in declared order, and the receiver-rooted query never reaches it"
    );
  least = xs: builtins.head (builtins.sort builtins.lessThan xs);
  # S1: `project` built with a `scope` whose `resolve` answers nothing.
  fxEmptied = import ./parametric-fixture.nix {
    genDelivery = genDeliveryWith (
      scope
      // {
        resolve =
          o: s: from:
          scope.resolve o s from // { answers = [ ]; };
      }
    );
    inherit aspects genMerge term;
  };
  editRow =
    relation: n: edit:
    relation
    // {
      byNode = relation.byNode // {
        ${n} = edit relation.byNode.${n};
      };
    };
  # S3: na lists nei's instance of ei, minted at another scope.
  eiAtNei = builtins.head fx.rel.byNode.nei.reaches.ei;
  overlisted = fx.withView (editRow fx.rel "na" (
    row:
    row
    // {
      reaches = row.reaches // {
        inherit (fx.rel.byNode.nei.reaches) ei;
      };
      vertices = row.vertices // {
        ${eiAtNei} = fx.rel.byNode.nei.vertices.${eiAtNei};
      };
      instantiates = row.instantiates // {
        ${eiAtNei} = fx.rel.byNode.nei.instantiates.${eiAtNei};
      };
      sites = row.sites // {
        ${eiAtNei} = fx.rel.byNode.nei.sites.${eiAtNei};
      };
    }
  )) "na";
  naRow = fx.rel.byNode.na;
  pAtNa = fx.iidOf "na" "p";
  plant = view: fx.withView (editRow fx.rel "na" (row: row // view)) "na";
  plantEdge =
    e:
    plant {
      reaches = naRow.reaches // {
        p = e;
      };
    };
  edgeFrom = "gen-delivery: project: the instance relation's edge";

  # ── THE FLEET CHECKS ON A ONE-HOST READ ── four hosts, the plant at h3, read
  # through h0's artifact and through the class spine: neither read deep-forces h3, so each cell reds
  # if its check moves under h3's own value.
  oneOfN =
    plant:
    import ./one-host-fixture.nix
      {
        inherit
          genDelivery
          aspects
          genMerge
          genSchema
          ;
      }
      {
        n = 4;
        inherit plant;
      };

  # ── THE DELIVERY-CLASS MAP'S REFUSALS ── nodes a, b, c carry T content (`web`); `withU` adds U
  # content (`extra`) at a. The expression deep-forces the realization, so a refusal on any spine
  # surfaces.
  mapped =
    {
      deliveryClasses,
      withU ? false,
      terminals ? {
        T1 = _: 1;
        T2 = _: 2;
      },
      selectNodes ? v: v.hosts,
    }:
    let
      cnf.keySemantics = {
        T.category = "class";
        U.category = "class";
      };
      values =
        (genMerge.evalModuleTree { } [
          ((aspects.mkAspectSchema cnf).mkAspectModule { })
          {
            options.hosts = genMerge.mkOption {
              type = genMerge.types.attrsOf genMerge.types.raw;
              default = { };
            };
          }
          {
            aspects.web.T.marks = [ "web" ];
            aspects.extra.U.marks = [ "u" ];
            hosts = {
              a.aspects = [ "web" ] ++ (if withU then [ "extra" ] else [ ]);
              b.aspects = [ "web" ];
              c.aspects = [ "web" ];
            };
          }
        ]).config;
      r = genDelivery.realize { } terminals (
        genDelivery.project {
          inherit selectNodes;
          inherit deliveryClasses;
        } cnf values
      );
    in
    builtins.deepSeq r r;
  pinMap = {
    a.T = "T1";
    b.T = "T1";
    c.T = "T2";
  };

  # The address fixture: `n` carries a and b content, `m` carries b only; terminals a and b.
  addressed =
    extraModules:
    genDelivery.realize { inherit extraModules; }
      {
        a = args: args;
        b = args: args;
      }
      {
        nodes = {
          n = {
            bindings = { };
            classes = {
              a = [ { from = "a"; } ];
              b = [ { from = "b"; } ];
            };
          };
          m = {
            bindings = { };
            classes.b = [ { from = "b"; } ];
          };
        };
      };
  # ── den-hoag-3i3et Part C: a node's own differing copies ── igloo writes `n big` and `n mid`, which
  # differ; iceberg writes `n flo`, equal to both, so the two are one id and the later entry a record.
  own = import ./own-copies-fixture.nix { inherit genDelivery aspects genMerge; };
  ownN = x: {
    name = "n";
    nixos.ns = [ x ];
  };
  ownSplit =
    own.project
      {
        igloo = [ "igloo" ];
        iceberg = [ "iceberg" ];
      }
      {
        igloo.includes = [
          (ownN 9007199254740993)
          (ownN 9007199254740992)
        ];
        iceberg.includes = [ (ownN 9007199254740992.0) ];
      };
  ownLater = builtins.elemAt ownSplit.nodes.igloo.elementIds.nixos 1;
  # A named value that includes itself, directly and through one other named value.
  ownSelf =
    let
      s = {
        name = "s";
        nixos.marks = [ "s" ];
        includes = [ s ];
      };
    in
    s;
  ownSelfStep =
    let
      s = {
        name = "s";
        nixos.marks = [ "s" ];
        includes = [ tt ];
      };
      tt = {
        name = "t";
        nixos.marks = [ "t" ];
        includes = [ s ];
      };
    in
    s;
  # gen-aspects' depth refusal (facts.nix `includeSitesDepthRefusal`), read at igloo's first include:
  # 256 levels of position 0.
  ownSelfRefusal =
    "gen-aspects: aspect 'igloo' nests inline include content deeper than the budget of 256 levels "
    + "(at include position ${builtins.concatStringsSep "." (builtins.genList (_: "0") 256)}). Content "
    + "nested that deeply is almost always CYCLIC, a literal that includes itself, and a reader following "
    + "it would never finish, so the include sites refuse by name here instead. Name the repeated content "
    + "as an aspect and include it by reference: a cycle between named aspects is well defined.";
  ownSelfRead =
    v: (own.project { igloo = [ "igloo" ]; } { igloo.includes = [ v ]; }).nodes.igloo.classes.nixos;
in
{
  # An unknown root argument is refused by name before `forced` resolves anything, so the throwing
  # `src` is never reached.
  flake.testsError.placed-guard-collision =
    let
      fixture = import ./placed-guard-collision-fixture.nix { inherit aspects genDelivery genMerge; };
      refuses = expr: {
        inherit expr;
        expectedError = {
          type = "ThrownError";
          msg = exactly ''gen-aspects: ambiguous cross-tree collision at placed guard 'w/includes/["a:1","aspects","w","includes",0]' under 'p' and 'q' (unlabelled origins). Set a distinct providerPrefix on mkAspectOption for each independent tree, or include one shared declaration by reference.'';
        };
      };
    in
    {
      test-classes-refuse = refuses (builtins.deepSeq (fixture.classes "both") null);
      test-membership-refuses = refuses (builtins.deepSeq (fixture.membership "both") null);
    }
    // builtins.listToAttrs (
      builtins.concatMap
        (
          order:
          builtins.concatMap
            (
              {
                shape,
                via ? false,
                through ? false,
              }:
              let
                variant =
                  if via then
                    "via"
                  else if through then
                    "fn"
                  else
                    shape;
                reader = import ./placed-guard-collision-fixture.nix {
                  inherit
                    aspects
                    genDelivery
                    genMerge
                    order
                    shape
                    via
                    through
                    ;
                };
                cell = kind: occurrence: {
                  name = "test-${order}-${variant}-${kind}-refuses";
                  value = {
                    expr = builtins.deepSeq (reader.walk "both" occurrence) null;
                    expectedError = {
                      type = "ThrownError";
                      msg =
                        if shape == "flat" then
                          (refuses null).expectedError.msg
                        else
                          "^gen-aspects: two inline include declarations render one anonymous node id '.*'"
                          + lib.escapeRegex " ('p' at include position 0, 'q' at include position 0). Each inclusion site is its own declaration and its own node, so this is a defect in the declaration key, not in the declarations; the node set refuses rather than keep one and drop the other."
                          + "$";
                    };
                  };
                };
              in
              [
                (cell "items" false)
                (cell "occurrences" true)
              ]
            )
            [
              { shape = "flat"; }
              { shape = "inline"; }
              { shape = "named"; }
              {
                shape = "flat";
                via = true;
              }
              {
                shape = "flat";
                through = true;
              }
            ]
        )
        [
          "shortlex"
          "preorder"
        ]
    );

  flake.testsError.root-entry.test-an-unknown-root-argument-is-refused-by-name-before-any-dependency = {
    expr = builtins.deepSeq (import ../default.nix {
      inherit prelude;
      src = _: throw "tests-error rootPlanted: a dependency was resolved before the check";
      bogus = 1;
    }) true;
    expectedError.msg =
      "^"
      + prelude.escapeRegex (
        prelude.refusals.unknownOption "gen-delivery" (builtins.attrNames (
          builtins.functionArgs (import ../default.nix)
        )) "bogus"
      )
      + "$";
  };

  # What was cut is the relation's answer: refused by name where none answers, and where a record written by
  # hand is not of gen-aspects' shape.
  flake.testsError.cuts =
    let
      cuts = import ./cuts-fixture.nix {
        inherit
          aspects
          doorOver
          genDelivery
          genMerge
          ;
      };
      r = cuts.run {
        scopes.h = [ "a" ];
        defs = [
          {
            a = cuts.cut [ "x" ] // cuts.inc [ "x" ];
            x = cuts.m "x";
          }
        ];
      };
      wants = "gen-delivery: project: the instance relation's `cut.h` must be { decided = { <place> = [ <aspect id> ]; }; pending = { <place> = [ <aspect id> ]; }; }, `{ }` where nothing was stopped; ";
      by-hand = h: what: {
        expr =
          builtins.length
            (r.projectWith {
              instances = r.instances // {
                cut = { inherit h; };
              };
            }).nodes.h.classes.T;
        expectedError.msg = exactly "${wants}${what}";
      };
    in
    {
      # An aspect that cuts is refused where no relation says what that stops, never delivered whole.
      test-a-cut-with-no-relation = {
        expr = (r.projectWith { }).nodes.h.classes.T == [ ];
        expectedError.msg = exactly "gen-delivery: project: aspect 'a' lists aspects under 'without', which are not to be visited below it, and no instance relation says what that stops: hand `instances`, gen-aspects' `instancesFor` over the same `cnf` and aspects, with this node among its scopes";
      };
      test-a-record-with-no-fields = by-hand { } "it lacks `decided`";
      test-a-record-with-no-pending = by-hand { decided = { }; } "it lacks `pending`";
      test-a-record-that-is-none = by-hand "x" "got string";
      test-a-record-with-a-list-for-a-map = by-hand {
        decided = [ ];
        pending = { };
      } "`decided` is list";
      test-a-record-with-no-list-at-a-place = by-hand {
        decided.a = "x";
        pending = { };
      } "`decided.\"a\"` is string";
      test-a-record-with-no-id-in-a-list = by-hand {
        decided.a = [ 1 ];
        pending = { };
      } "`decided.\"a\"` is a list that holds something other than an id";
    };
  # A function in a plain aspect's list that an instance leads to and no condition decides. Where the scope itself asks
  # for it the relation gives the reason, and that is the refusal; where a user does, it is the sealed refusal.
  flake.testsError.own-ways =
    let
      F = import ./cuts-fixture.nix {
        inherit
          aspects
          doorOver
          genDelivery
          genMerge
          ;
      };
      inherit (F) inc m;
      build =
        members:
        builtins.length
          (F.run {
            scopes.h = members;
            defs = [
              {
                w = inc [ (aspects.guard (aspects.pred.has "someone") (m "w")) ];
              }
            ];
            fns = {
              fnW = { host, ... }: inc [ "w" ];
              ofUserW = { host, user, ... }: inc [ "w" ];
            };
          }).projected.nodes.h.classes.T;
      sealedAt =
        a: exactly (builtins.replaceStrings [ "aspect 'a'" ] [ "aspect '${a}'" ] (sealedInclude "0"));
    in
    {
      test-an-undecided-function-refuses-with-the-relations-reason = {
        expr = build [ "fnW" ];
        expectedError.msg = "^gen-aspects\\.instancesFor \\(node 'h'\\): function-undecided: no condition decides the function at 'w/includes/[^']*', .* it tests `someone`, .*$";
      };
      test-an-undecided-function-below-a-user-refuses-as-sealed = {
        expr = build [ "ofUserW" ];
        expectedError.msg = sealedAt "w";
      };
    };

  flake.testsError = {
    test-unhandled-element-at-source = {
      expr = (import ./element-fixture.nix { inherit aspects withAspects genMerge; }).count { } [ "a" ];
      expectedError.msg = exactly "gen-delivery: project: aspect 'a' has unhandled include element 'activate' at position 0";
    };
    test-handled-element-preserves-cnf-refusal =
      let
        name = "gen-aspects.mkIncludeElement";
        # The standalone lock predates the constructor. Exercise the same closed door there.
        reader =
          if aspects ? mkIncludeElement then
            genDelivery
          else
            withAspects (
              aspects
              // {
                mkIncludeElement =
                  prelude.door
                    {
                      inherit name;
                      optional = aspects.cnfKeys;
                    }
                    (
                      _: _: _:
                      { }
                    );
              }
            );
      in
      {
        expr = reader.project { handledElements.activate = true; } { notAnOption = true; } { };
        expectedError.msg = exactly (refusals.unknownOption name aspects.cnfKeys "notAnOption");
      };
    test-unknown-handled-element = {
      expr = genDelivery.project { handledElements.unknown = true; } { } { };
      expectedError.msg = exactly "gen-delivery: project: handledElements.unknown must name a declared include element and be true";
    };
    # A later copy's entry is `{ id; copy; }`, so a consumer that stamps a module `key` from an entry stops
    # with an error, never drops the copy in silence (README, "An id may repeat within a node").
    test-a-later-copys-entry-as-a-module-key-stops = {
      expr =
        builtins.deepSeq
          (lib.evalModules {
            modules = [
              { key = ownLater; }
            ];
          }).config
          null;
      # the store path in the id varies with the checkout, so it is matched, not spelled
      expectedError.msg =
        "^"
        + lib.escapeRegex "cannot coerce a set to a string: { copy = 1; id = \"@/includes/n@"
        + ".*"
        + lib.escapeRegex "\"; }"
        + "$";
    };
    # A named value that includes itself is refused by name, directly and through one step, never an
    # evaluator stack overflow.
    test-a-value-including-itself-is-refused-by-name = {
      expr = builtins.deepSeq (ownSelfRead ownSelf) null;
      expectedError.msg = exactly ownSelfRefusal;
    };
    test-a-value-including-itself-through-one-step-is-refused-by-name = {
      expr = builtins.deepSeq (ownSelfRead ownSelfStep) null;
      expectedError.msg = exactly ownSelfRefusal;
    };
    # THE MISSING DECLARATION INPUT. Its suite cell asserts THAT the surface refuses; this one
    # asserts it refuses AS the missing category source, which is the half that distinguishes it
    # from the refusal below and from any other throw the projection could produce. `cnf` is a
    # positional operand, so its absence is written as `null`, the absent state.
    test-missing-category-source-names-the-input = {
      expr = (genDelivery.project { } null { }).aspects;
      expectedError.msg = exactly missingCategorySource;
    };

    # THE MISSING NODE SELECTOR — the root cause of the hub's silent empty. A default here
    # (`v: v.<name> or { }`) turned a registry spelled anything but `<name>` into a well-typed empty
    # one; the formal now has no default and names itself. `cnf.keySemantics = { }` is LOAD-BEARING,
    # not decoration: the declaration must be present or `requireCnf` fires first under `project`'s
    # `seq` and this cell would assert the wrong refusal while still reading green.
    test-missing-node-selector-names-the-formal = {
      expr = (genDelivery.project { } { keySemantics = { }; } { }).nodes;
      expectedError.msg = exactly noNodeSelector;
    };

    # The caller-supplied selector must return the instance registry. A non-attrset result would
    # otherwise die inside `mapAttrs` as an anonymous "expected a set", naming neither the surface
    # nor the argument that produced it. The declaration IS present here, so the two refusals are
    # reachable independently rather than one shadowing the other.
    test-select-nodes-non-attrset-refuses-by-name = {
      expr =
        (genDelivery.project { selectNodes = _: "not an attrset"; } { keySemantics = { }; } { }).nodes;
      expectedError.msg = exactly "gen-delivery: project: selectNodes must return an attrset of node instances ({ <node> = <instance>; }), got string";
    };

    # A DUPLICATED layer in `layerOrder`. The seeded shape keeps every declared layer present and
    # names no unknown one, so neither sibling refusal in the totality check is reachable — only the
    # duplicate clause can throw here, and the pattern asserts the duplicated layer is NAMED. The
    # empty projection makes the same point the suite's no-nodes cell does: the check is forced at
    # realize's root, not inside the per-node fold.
    test-duplicate-layer-refuses-by-name = {
      expr = genDelivery.realize {
        layerOrder = [
          "projection"
          "projection"
          "global"
          "refinement"
        ];
      } { nixos = args: args; } { nodes = { }; };
      expectedError.msg = exactly duplicateLayer;
    };

    # ── THE ADDRESSED INLET: every address a point of the realization, or a refusal by name ──
    # R0 — A CLASS VALUE THAT IS NOT AN ATTRSET. Read as class `n`, a list would be dropped silently.
    # Refused at the root, so the result's own WHNF names it, and the refusal states the class-major
    # shape and nothing else, whatever the key names: `n` (a node) and `a` (a genuine class) read
    # the same message.
    test-a-class-value-that-is-not-an-attrset-refuses-by-name = {
      expr = addressed { n = [ { x = 1; } ]; };
      expectedError.msg = exactly (notClassMajor "n");
    };
    test-a-genuine-class-value-that-is-not-an-attrset-refuses-by-name = {
      expr = addressed { a = [ { x = 1; } ]; };
      expectedError.msg = exactly (notClassMajor "a");
    };
    # R1 — the class has no terminal, so nothing realizes it.
    test-extras-for-a-class-with-no-terminal-refuse-by-name = {
      expr = addressed { d.n = [ { x = 1; } ]; };
      expectedError.msg = exactly "gen-delivery: realize: extraModules.d.n addresses class d, which has no terminal — the extras would be dropped";
    };
    # R2 — the node is not projected. Refused on the addressed class's spine.
    test-extras-for-an-unprojected-node-refuse-by-name = {
      expr = (addressed { a.z = [ { x = 1; } ]; }).a;
      expectedError.msg = exactly "gen-delivery: realize: extraModules.a addresses node z, which the projection does not carry — the extras would be dropped";
    };
    # R3 — the node carries no declared content for the class, so the class does not realize there
    # and the extras cannot create a realization. `m` IS projected (it realizes b), so R2 cannot
    # shadow this refusal.
    test-extras-where-the-class-does-not-realize-refuse-by-name = {
      expr = (addressed { a.m = [ { x = 1; } ]; }).a;
      expectedError.msg = exactly noDeclaredContent;
    };

    # R4 — DECLARED CONTENT addressed to a class with no terminal: the content arm of R1, refused
    # at the root for the same reason.
    test-content-for-a-class-with-no-terminal-refuses-by-name = {
      expr =
        (genDelivery.realize { } { a = args: args; } {
          nodes.n = {
            bindings = { };
            classes = {
              a = [ { from = "a"; } ];
              d = [ { from = "d"; } ];
            };
          };
        }).a;
      expectedError.msg = exactly "gen-delivery: realize: node n carries declared d content, and class d has no terminal — the content would be dropped";
    };

    # ── THE INCLUDE CLOSURE: each refusal names its subject ──
    # `ci/tests/include-closure.nix` pins that these are catchable and reach-local; these pin WHICH
    # refusal fired, since a closure refusing for the wrong reason reads green there.
    test-member-naming-no-aspect-names-it = {
      expr = closureClasses [ "a" "ghost" ] [ { aspects.a.nixos.marks = [ "a" ]; } ];
      expectedError.msg = exactly memberUnknown;
    };
    test-declaration-member-names-the-node = {
      expr = closureClasses [ { nixos.marks = [ "decl" ]; } ] [ ];
      expectedError.msg = exactly memberNotIdentifier;
    };
    test-foreign-include-names-origin-and-position = {
      expr =
        closureClasses
          [ "a" ]
          [
            {
              aspects.a.includes = [
                (aspects.keyRef {
                  origin = [ "acme" ];
                  path = [ "ssh" ];
                })
              ];
            }
          ];
      expectedError.msg = exactly foreignInclude;
    };
    # A SITE REFUSAL AT A NODE WITH NO CLASS CONTENT (den-hoag-7z9yc arm 1, gate B2). The node's only
    # aspect carries no class content and a foreign include, and `realize` has a terminal for every
    # class, so nothing reads an element: the refusal comes through the count `realize` asks
    # (`classes.nixos == [ ]`), which reads each item's decision only after its vertex's sites pass
    # `succ`'s refusals. RED (a decision that skips them): every list is `[ ]` and the node is
    # skipped silently.
    test-site-refusal-at-a-node-with-no-class-content = {
      expr =
        builtins.attrNames
          (genDelivery.realize { } { nixos = _: null; } (
            closureProjected
              [ "a" ]
              [
                {
                  aspects.a.includes = [
                    (aspects.keyRef {
                      origin = [ "acme" ];
                      path = [ "ssh" ];
                    })
                  ];
                }
              ]
          )).nixos;
      expectedError.msg = exactly foreignInclude;
    };
    # A context closure at an include position is refused UPSTREAM, by gen-aspects, naming the door;
    # the user still meets a named refusal for this input.
    test-sealed-include-names-the-position = {
      expr = closureClasses [ "a" ] [ { aspects.a.includes = [ hostFn ]; } ];
      expectedError.msg = upstreamClosureRefusal "a.includes.[definition 1-entry 1]";
    };
    # The shape that reaches delivery's own sealed-include refusal: a guard carrier at the include position.
    test-sealed-guard-include-names-the-position = {
      expr = closureClasses [ "a" ] (carrierAt (s: [ s ]));
      expectedError.msg = exactly (sealedInclude "0");
    };
    # A guard placed at the position is its anonymous node, reached with no instance handed: the
    # no-instance door names the node by its declaration key. RED (before 42j86): the sealed refusal.
    test-placed-guard-names-its-anonymous-node = {
      expr = closureClasses [ "a" ] [ { aspects.a.includes = [ hostGuard ]; } ];
      expectedError.msg = exactly (
        noInstance "server" "a/includes/[\"a:3\",\"aspects\",\"a\",\"includes\",0]" null
      );
    };
    # Inside inline content, the anonymous node's key is the path from the aspect it was written in.
    test-nested-placed-guard-names-its-anonymous-node = {
      expr =
        closureClasses
          [ "a" ]
          [
            {
              aspects.a.includes = [
                {
                  nixos.marks = [ "i" ];
                  includes = [
                    { nixos.marks = [ "j" ]; }
                    hostGuard
                  ];
                }
              ];
            }
          ];
      expectedError.msg = exactly (
        noInstance "server"
          "a/includes/[\"a:3\",\"aspects\",\"a\",\"includes\",0,\"imports\",0,\"includes\",1]"
          null
      );
    };
    # At depth, the position names each enclosing include element by its declaration address (the
    # declaring module's anchor and the path to the element, where its tree is evaluated), then the
    # closure's own `includes` segment.
    test-nested-sealed-include-names-the-position-path = {
      expr =
        closureClasses
          [ "a" ]
          [
            {
              aspects.a.includes = [
                {
                  nixos.marks = [ "i" ];
                  includes = [
                    { nixos.marks = [ "j" ]; }
                    hostFn
                  ];
                }
              ];
            }
          ];
      expectedError.msg = upstreamClosureRefusal ''a.includes.["a:3","aspects","a","includes",0].includes.[definition 1-entry 2]'';
    };
    # Inside inline content, the refusal names the anonymous node and then the aspect it was written
    # in, and the position is still the path from that aspect.
    test-nested-sealed-guard-include-names-the-position-path = {
      expr = closureClasses [ "a" ] (
        carrierAt (s: [
          {
            nixos.marks = [ "i" ];
            includes = [
              { nixos.marks = [ "j" ]; }
              s
            ];
          }
        ])
      );
      expectedError.msg = exactly (
        sealedInlineInclude "a/includes/[\"a:3\",\"aspects\",\"a\",\"includes\",0]" "0.1"
      );
    };
    # Two anonymous levels down, the host is still the aspect the content was written in, and the
    # path runs from it: the inner declaration's record is the one its host's content reaches.
    test-doubly-nested-sealed-guard-include-names-the-host = {
      expr = closureClasses [ "a" ] (
        carrierAt (s: [
          {
            nixos.marks = [ "i" ];
            includes = [
              {
                nixos.marks = [ "j" ];
                includes = [ s ];
              }
            ];
          }
        ])
      );
      expectedError.msg = exactly (
        sealedInlineInclude "a/includes/[\"a:3\",\"aspects\",\"a\",\"includes\",0,\"imports\",0,\"includes\",0]" "0.0.0"
      );
    };
    # A named element inside an anonymous declaration is its class's node,
    # which nests under no host (its key carries none): the refusal names the class, whose §2 key spells
    # the `name`'s position and file (a store path, matched by shape), and the position inside it.
    test-sealed-guard-in-a-named-element-inside-inline-content-names-its-class = {
      expr = closureClasses [ "a" ] (
        carrierAt (s: [
          {
            nixos.marks = [ "i" ];
            includes = [
              {
                name = "t";
                nixos.marks = [ "t" ];
                includes = [ s ];
              }
            ];
          }
        ])
      );
      expectedError.msg =
        "^"
        + lib.escapeRegex "gen-delivery: project: aspect '@/includes/t@"
        + "[0-9]+:[0-9]+:[^']*tests-error\\.nix"
        + lib.escapeRegex (
          "' carries at include position 0 an element that is "
          + "neither a reference to an aspect nor inline aspect content: a guard there is not a declared "
          + "aspect, so the instance relation can hold no instance of it (declare it as a named aspect and "
          + "include it by key), and any other value (a list, a number) is not an aspect"
        )
        + "$";
    };
    test-parametric-node-names-it-and-the-interim = {
      expr =
        closureClasses
          [ "p" ]
          [
            { aspects.p.nixos.marks = [ "attr" ]; }
            { aspects.p = hostFn; }
          ];
      expectedError.msg = upstreamClosureRefusal "p";
    };
    test-parametric-guard-node-names-the-node-scope-door = {
      expr =
        closureClasses
          [ "p" ]
          [
            { aspects.p.nixos.marks = [ "attr" ]; }
            { aspects.p = hostGuard; }
          ];
      expectedError.msg = exactly (noInstance "server" "p" null);
    };
    # gen-aspects publishes a parametric declaration's members, `deferred`
    # where an element reads the context. The closure never walks a guard leaf's members: they exist
    # only where its condition holds. So the reached guard node, handed no instances, reads the
    # no-instance door, never a sealed-content refusal naming a guard its include position does not hold.
    test-parametric-guard-node-with-deferred-member-names-it = {
      expr =
        closureClasses
          [ "p" ]
          [
            {
              aspects.p = aspects.guard (aspects.pred.has "host") { includes = [ (term.readCtx "host" [ ]) ]; };
            }
          ];
      expectedError.msg = exactly (noInstance "server" "p" null);
    };

    # ── THE PROJECTION-PARITY DOOR ──
    # S1 (O4): an emptied query refuses by the second arm, naming the first member reach that leaves
    # the projection: `web`, `na`'s first member. The expectation reads the facts, never `project`,
    # so a broken projection reds this cell alone. RED (no query read): `na` delivers
    # `[ web, inst ×4, ha ]` at rc 0; RED (the start keys not forced before the answers are read):
    # the expression evaluates without error.
    test-emptied-query-names-the-parity-door = {
      expr = fxEmptied.withRel.nodes.na.elementIds;
      expectedError.msg = exactly (parity "na" (fx.factIdOf "web") false);
    };
    test-lost-inline-position-names-the-parity-door =
      let
        inline = "${fx.iidOf "nei" "ei"}/includes/0";
        items = fx.withRel.contentGraph.nei.items;
        key = builtins.head (builtins.filter (k: items.${k}.eid == inline) (builtins.attrNames items));
        trimmed = import ./parametric-fixture.nix {
          genDelivery = genDeliveryWith (
            scope
            // {
              resolve =
                o: reader: from:
                let
                  r = scope.resolve o reader from;
                in
                if from == builtins.toJSON [ ] then
                  r // { answers = builtins.filter (a: a.node != key) r.answers; }
                else
                  r;
            }
          );
          inherit aspects genMerge term;
        };
      in
      {
        expr = builtins.deepSeq trimmed.withRel.nodes.nei.elementIds null;
        expectedError.msg = exactly (parity "nei" inline true);
      };
    # S3: an instance `reaches.na` lists and `na`'s include sites never reach refuses by the first
    # arm, naming the least over-listed vertex (`ei@nei` or an instance nested in it). RED (the walk
    # alone): `na` delivers unchanged at rc 0.
    test-over-listed-relation-names-the-parity-door = {
      expr = overlisted;
      expectedError.msg = exactly (
        parity "na" (least (
          [ eiAtNei ] ++ builtins.concatLists (builtins.attrValues (naRow.nestedAt.${eiAtNei} or { }))
        )) true
      );
    };

    # ── THE INSTANCE RELATION'S DOORS ──
    # W3: a node the relation was handed no scope for reaches `p`; undecided, so it refuses.
    test-unhanded-node-reaching-a-parametric-node-names-the-node-scope-door = {
      expr = fx.mW "nmiss";
      expectedError.msg = exactly (noInstance "nmiss" "p" null);
    };
    # The undecided door under the OPEN world: a condition testing a name nobody supplies is refused (R),
    # so the relation neither lists nor declines the guard, reached directly or nested, and the message
    # names what it tests; `nomit`'s TRUE `p` was never walked, its member omitted from the scope.
    test-condition-false-reach-names-the-undecided-door = {
      expr = fx.unsupplied.direct;
      expectedError.msg = exactly (
        undecidedOver [
          "user"
          "usr"
        ] "n" "typo" null
      );
    };
    test-condition-false-nested-reach-names-the-undecided-door = {
      expr = fx.unsupplied.nested;
      expectedError.msg = exactly (
        undecidedOver [
          "user"
          "usr"
        ] "nn" "typo" fx.unsupplied.outer
      );
    };
    test-omitted-member-names-the-undecided-door = {
      expr = fx.mW "nomit";
      expectedError.msg = exactly (undecided "nomit" "p" null);
    };
    # Under the closed world the omitted member still names the undecided door (it was
    # never walked), and a declined list that is not a list names its own door.
    test-omitted-member-closed-world-names-the-undecided-door = {
      expr = fx.mCw "nomit";
      expectedError.msg = exactly (undecided "nomit" "p" null);
    };
    # Arm 1 needs the scope's edge entry: an instance with no `nestedAt.<node>` entry meets the
    # no-instance door even where `declined.nestedAt.<node>` lists the id (a hand-built or sliced
    # relation).
    # RED (arm 1 read before the entry check): `nhe` delivers `[ eu ]`.
    test-declined-without-an-edge-entry-names-the-no-instance-door =
      let
        eu = builtins.head fx.relCw.reaches.nhe.eu;
      in
      {
        expr = fx.withViewCw (editRow fx.relCw "nhe" (
          row: row // { nestedAt = removeAttrs row.nestedAt [ eu ]; }
        )) "nhe";
        expectedError.msg = exactly (noInstance "nhe" "hm" eu);
      };
    test-declined-not-a-list-names-the-door = {
      expr = fx.withViewCw (editRow fx.relCw "nh" (
        row:
        row
        // {
          declined = row.declined // {
            reaches = "hm";
          };
        }
      )) "nh";
      expectedError.msg = exactly (declinedNotList "nh" "string");
    };
    # A carrier admits every tuple, so a missing instance is undecided.
    test-carrier-without-an-instance-in-a-handed-scope-names-the-node-scope-door = {
      expr = plant { reaches = removeAttrs naRow.reaches [ "s" ]; };
      expectedError.msg = exactly (noInstance "na" "s" null);
    };
    test-instance-without-a-nested-entry-names-the-instance-scope-door = {
      expr = fx.withView (editRow fx.rel "nb" (row: row // { nestedAt = { }; })) "nb";
      expectedError.msg = exactly (noInstance "nb" "q" (fx.iidOf "nb" "e"));
    };
    # W8a: the edge names an instance the relation holds no vertex for.
    test-edge-to-a-missing-vertex-names-it = {
      expr = plant { vertices = removeAttrs naRow.vertices [ pAtNa ]; };
      expectedError.msg = exactly "${edgeFrom} from 'na' names instance '${pAtNa}', which it holds no vertex for";
    };
    # W8b: the vertex listed under `p` instantiates another declaration.
    test-edge-to-another-declarations-instance-names-the-i-edge = {
      expr = plant {
        instantiates = naRow.instantiates // {
          ${pAtNa} = [ "q" ];
        };
      };
      expectedError.msg = exactly "${edgeFrom} from 'na' lists instance '${pAtNa}' under aspect 'p', and it does not instantiate 'p'";
    };
    # K2: each malformed view shape is refused by a named, catchable door where the walk reads it.
    test-edge-list-not-a-list-names-it = {
      expr = plantEdge "oops";
      expectedError.msg = exactly "${edgeFrom}s from 'na' under aspect 'p' must be a list of instance ids, got string";
    };
    test-edge-id-not-a-string-names-it = {
      expr = plantEdge [ 5 ];
      expectedError.msg = exactly "${edgeFrom} from 'na' under aspect 'p' names an instance with a value of type int, not an instance id (a string)";
    };
    test-vertex-entry-not-an-attrset-names-it = {
      expr = plant {
        vertices = naRow.vertices // {
          ${pAtNa} = naRow.vertices.${pAtNa} // {
            entry = 5;
          };
        };
      };
      expectedError.msg = exactly "gen-delivery: project: the instance relation's vertex '${pAtNa}' is not an attrset carrying an attrset `entry`";
    };
    test-scope-edges-not-an-attrset-names-it = {
      expr = plant {
        reaches = 5;
      };
      expectedError.msg = exactly "${edgeFrom}s from 'na' must be an attrset { <aspect> = [ <instance id> ]; }, got int";
    };
    test-nested-scope-edges-not-an-attrset-names-the-instance = {
      expr = plant {
        nestedAt = naRow.nestedAt // {
          ${pAtNa} = 5;
        };
      };
      expectedError.msg = exactly "${edgeFrom}s from '${pAtNa}' must be an attrset { <aspect> = [ <instance id> ]; }, got int";
    };
    # W12 (and D4): the relation is the producer's whole record; a non-record and a partial one refuse.
    test-bad-vertices-refuses-when-delivery-opens-the-full-relation = {
      expr =
        (fx.projectWith {
          instances = fx.rel // {
            byNode = { };
            vertices = "x";
          };
        }).contentGraph.na;
      expectedError.msg = exactly instancesShape;
    };
    # An earlier gen-aspects says nothing of cuts, and would take a scope's own list without a word.
    test-a-relation-that-says-nothing-of-cuts = {
      expr = (fx.projectWith { instances = removeAttrs fx.rel [ "cut" ]; }).contentGraph.na;
      expectedError.msg = exactly instancesShape;
    };
    test-bad-instantiates-refuses-when-delivery-opens-the-full-relation = {
      expr =
        (fx.projectWith {
          instances = fx.rel // {
            byNode = { };
            instantiates = "x";
          };
        }).contentGraph.na;
      expectedError.msg = exactly instancesShape;
    };
    test-bad-reaches-refuses-when-delivery-opens-the-full-relation = {
      expr =
        (fx.projectWith {
          instances = fx.rel // {
            byNode = { };
            reaches = "x";
          };
        }).contentGraph.na;
      expectedError.msg = exactly instancesShape;
    };
    test-bad-nestedAt-refuses-when-delivery-opens-the-full-relation = {
      expr =
        (fx.projectWith {
          instances = fx.rel // {
            byNode = { };
            nestedAt = "x";
          };
        }).contentGraph.na;
      expectedError.msg = exactly instancesShape;
    };
    test-bad-declined-refuses-when-delivery-opens-the-full-relation = {
      expr =
        (fx.projectWith {
          instances = fx.rel // {
            byNode = { };
            declined = "x";
          };
        }).contentGraph.na;
      expectedError.msg = exactly instancesShape;
    };
    test-instances-not-a-relation-names-it = {
      expr = fx.projectWith { instances = 5; };
      expectedError.msg = exactly instancesShape;
    };
    test-instances-partial-relation-names-it = {
      expr = fx.projectWith { instances.vertices = { }; };
      expectedError.msg = exactly instancesShape;
    };

    # ── THE DELIVERY-CLASS MAP: each door names its subject ──
    # E1–E5 are forced at `project`'s root; E6/E7 on the node's `classes` spine; E8 is realize's
    # existing content check, re-asserted under the map.
    test-delivery-classes-not-an-attrset-refuses-by-name = {
      expr = mapped { deliveryClasses = "T1"; };
      expectedError.msg = exactly "gen-delivery: project: deliveryClasses must be an attrset { <node> = { <authored class> = <delivery class>; }; }, got string";
    };
    test-delivery-classes-entry-not-an-attrset-refuses-by-name = {
      expr = mapped {
        deliveryClasses = pinMap // {
          a = "T1";
        };
      };
      expectedError.msg = exactly "gen-delivery: project: deliveryClasses.a must be an attrset { <authored class> = <delivery class>; }, got string";
    };
    test-delivery-classes-unknown-node-refuses-by-name = {
      expr = mapped {
        deliveryClasses = pinMap // {
          z.T = "T1";
        };
      };
      expectedError.msg = exactly "gen-delivery: project: deliveryClasses names node 'z', which the projection does not carry; the entry would readdress nothing";
    };
    # A selector returning a non-attrset is the SELECTOR's fault, so the map's node check must not
    # fire first and blame the entry.
    test-delivery-classes-bad-selector-names-the-selector = {
      expr = mapped {
        deliveryClasses = pinMap;
        selectNodes = _: "oops";
      };
      expectedError.msg = exactly "gen-delivery: project: selectNodes must return an attrset of node instances ({ <node> = <instance>; }), got string";
    };
    test-delivery-classes-undeclared-class-refuses-by-name = {
      expr = mapped {
        deliveryClasses = pinMap // {
          a = {
            T = "T1";
            marks = "T1";
          };
        };
      };
      expectedError.msg = exactly "gen-delivery: project: deliveryClasses.a.marks readdresses 'marks', which is not declared category \"class\" in cnf";
    };
    test-delivery-classes-non-string-target-refuses-by-name = {
      expr = mapped {
        deliveryClasses = pinMap // {
          a.T = [
            "T1"
            "T2"
          ];
        };
      };
      expectedError.msg = exactly "gen-delivery: project: deliveryClasses.a.T must be one delivery class name (a string), got list; an authored class is delivered to exactly one delivery class";
    };
    # The collision's demand scope (den-hoag-7z9yc arm 1, cell 14): authored A and B land in Y, so
    # Y's list refuses by name where it is read, and X beside it reads clean (`one-declared-key-set`).
    test-a-delivery-collision-refuses-where-its-class-is-read = {
      expr =
        let
          cnf.keySemantics = lib.genAttrs [ "A" "B" "X" ] (_: {
            category = "class";
          });
          values =
            (genMerge.evalModuleTree { } [
              ((aspects.mkAspectSchema cnf).mkAspectModule { })
              {
                aspects.x = {
                  A.marks = [ "a" ];
                  B.marks = [ "b" ];
                  X.marks = [ "x" ];
                };
              }
            ]).config;
          p = genDelivery.project {
            selectNodes = _: { h0.aspects = [ "x" ]; };
            deliveryClasses.h0 = {
              A = "Y";
              B = "Y";
            };
          } cnf values;
        in
        builtins.length p.nodes.h0.classes.Y;
      expectedError.msg = exactly "gen-delivery: project: authored classes A, B at node 'h0' land in one delivery class 'Y' under deliveryClasses; their contents would merge in one terminal";
    };
    test-delivery-classes-two-entries-landing-together-refuse-by-name = {
      expr = mapped {
        withU = true;
        deliveryClasses = pinMap // {
          a = {
            T = "T1";
            U = "T1";
          };
        };
      };
      expectedError.msg = exactly "gen-delivery: project: authored classes T, U at node 'a' land in one delivery class 'T1' under deliveryClasses; their contents would merge in one terminal";
    };
    # One side is the identity: U was not sent by an entry, and T lands on it.
    test-delivery-classes-entry-landing-on-the-identity-refuses-by-name = {
      expr = mapped {
        withU = true;
        deliveryClasses = pinMap // {
          a.T = "U";
        };
        terminals = {
          U = _: 0;
          T1 = _: 1;
          T2 = _: 2;
        };
      };
      expectedError.msg = exactly "gen-delivery: project: authored classes T, U at node 'a' land in one delivery class 'U' under deliveryClasses; their contents would merge in one terminal";
    };
    # ── THE FLEET CHECKS ON A ONE-HOST READ ──
    test-one-host-read-refuses-another-nodes-content-with-no-terminal = {
      expr = (oneOfN "content").one;
      expectedError.msg = exactly "gen-delivery: realize: node h3 carries declared U content, and class U has no terminal — the content would be dropped";
    };
    test-spine-read-refuses-another-nodes-content-with-no-terminal = {
      expr = (oneOfN "content").spine;
      expectedError.msg = exactly "gen-delivery: realize: node h3 carries declared U content, and class U has no terminal — the content would be dropped";
    };
    test-one-host-read-refuses-extras-addressed-to-another-node-with-no-content = {
      expr = (oneOfN "addressed").one;
      expectedError.msg = exactly "gen-delivery: realize: extraModules.T.h3 addresses a node with no declared T content — a delivery class realizes only on declared content, so T does not realize there and the extras would be dropped";
    };
    test-spine-read-refuses-extras-addressed-to-another-node-with-no-content = {
      expr = (oneOfN "addressed").spine;
      expectedError.msg = exactly "gen-delivery: realize: extraModules.T.h3 addresses a node with no declared T content — a delivery class realizes only on declared content, so T does not realize there and the extras would be dropped";
    };
    test-one-host-read-refuses-another-nodes-delivery-class-collision = {
      expr = (oneOfN "collision").one;
      expectedError.msg = exactly "gen-delivery: project: authored classes T, U at node 'h3' land in one delivery class 'T' under deliveryClasses; their contents would merge in one terminal";
    };
    test-spine-read-refuses-another-nodes-delivery-class-collision = {
      expr = (oneOfN "collision").spine;
      expectedError.msg = exactly "gen-delivery: project: authored classes T, U at node 'h3' land in one delivery class 'T' under deliveryClasses; their contents would merge in one terminal";
    };
    test-delivery-classes-missing-entry-refuses-at-the-content-check = {
      expr = mapped {
        deliveryClasses = {
          a.T = "T1";
          b.T = "T1";
        };
      };
      expectedError.msg = exactly "gen-delivery: realize: node c carries declared T content, and class T has no terminal — the content would be dropped";
    };

    # ── THE DOOR CHECKS: each refusal names the door, then the primitive ──
    # `ci/tests/doors.nix` pins that these are catchable; these pin WHICH refusal fired. Both doors
    # take their options first, one closed set: an unknown option, a non-set options argument and
    # the old one-record shape (whose first field is not an option) are each refused by name at
    # `f opts`, before any operand.
    test-project-unknown-option-names-the-door = {
      expr = genDelivery.project { notAnOption = 1; };
      expectedError.msg = exactly (
        refusals.unknownOption "gen-delivery.project" [
          "selectNodes"
          "deliveryClasses"
          "instances"
          "order"
          "handledElements"
        ] "notAnOption"
      );
    };
    test-project-old-one-record-shape-names-the-door = {
      expr = genDelivery.project {
        cnf.keySemantics = { };
        values = { };
      };
      expectedError.msg = exactly (
        refusals.unknownOption "gen-delivery.project" [
          "selectNodes"
          "deliveryClasses"
          "instances"
          "order"
          "handledElements"
        ] "cnf"
      );
    };
    test-project-non-set-names-the-door = {
      expr = genDelivery.project 1;
      expectedError.msg = exactly (
        refusals.optionsNotASet "gen-delivery.project" [
          "selectNodes"
          "deliveryClasses"
          "instances"
          "order"
          "handledElements"
        ] 1
      );
    };
    test-realize-unknown-option-names-the-door = {
      expr = genDelivery.realize { notAnOption = 1; };
      expectedError.msg = exactly (
        refusals.unknownOption "gen-delivery.realize" [
          "bindings"
          "refinements"
          "layerOrder"
          "extraModules"
        ] "notAnOption"
      );
    };
    test-realize-old-one-record-shape-names-the-door = {
      expr = genDelivery.realize {
        projected.nodes = { };
        terminals = { };
      };
      expectedError.msg = exactly (
        refusals.unknownOption "gen-delivery.realize" [
          "bindings"
          "refinements"
          "layerOrder"
          "extraModules"
        ] "projected"
      );
    };
    test-realize-non-set-names-the-door = {
      expr = genDelivery.realize 1;
      expectedError.msg = exactly (
        refusals.optionsNotASet "gen-delivery.realize" [
          "bindings"
          "refinements"
          "layerOrder"
          "extraModules"
        ] 1
      );
    };

    # ── A GUARD PLACED AT AN INCLUDE, reached with an instance relation (den-hoag-42j86) ──
    # Under the OPEN world a name nobody supplies neither lists nor declines the anonymous node, so the
    # undecided door names it, as it names a named guard (CONTROL `…-named-guard-…`). A reached body
    # that throws is forced where the condition holds and refuses there, never dropped.
    test-placed-guard-undecided-names-the-anonymous-node =
      placedRun { open = true; }
        [
          { aspects.a.includes = [ nobodyGuard ]; }
        ]
        "bare"
        (undecidedOver [ "nobody" ] "bare" "a/includes/[\"a:3\",\"aspects\",\"a\",\"includes\",0]" null);
    test-placed-guard-undecided-control-names-the-named-guard = placedRun { open = true; } [
      {
        aspects.a.includes = [ "n" ];
        aspects.n = nobodyGuard;
      }
    ] "bare" (undecidedOver [ "nobody" ] "bare" "n" null);
    test-placed-guard-forced-body-refuses-where-delivered = placedRun { } [
      {
        aspects.a.includes = [
          (aspects.guard (aspects.pred.has "host") { nixos.marks = throw "BODY-FORCED"; })
        ];
      }
    ] "box" "BODY-FORCED";

    # ── AN UNDECIDED REACH THE RELATION EXPLAINS is refused in the relation's words ──
    # At the node, inside an instance, and at a part of the instance itself, whose declaration names it; in the
    # membership graph as in what is delivered. RED (the reason unread): the undecided door twice, then the
    # sealed one.
    test-an-explained-undecided-member = saidBy received "low" (_: {
      reaches.low = "WHY";
    });
    test-an-explained-undecided-include = saidBy received "outer" (iid: {
      nestedAt.${iid}.low = "WHY";
    });
    test-an-explained-undecided-part = saidBy received "holder" (iid: {
      nestedAt.${iid}.holder = "WHY";
    });
    test-an-explained-undecided-member-in-the-membership-graph = saidBy stepsOf "low" (_: {
      reaches.low = "WHY";
    });
    test-an-explained-undecided-include-in-the-membership-graph = saidBy stepsOf "outer" (iid: {
      nestedAt.${iid}.low = "WHY";
    });
    test-an-explained-undecided-part-in-the-membership-graph = saidBy stepsOf "holder" (iid: {
      nestedAt.${iid}.holder = "WHY";
    });

    # ── A REPEATED NAMED COPY whose part ONE instance cannot decide ──
    # Refused under both namings of the two guards. RED where the answer follows which copy is kept, and so
    # an instance id: one of the two namings is then served without a word.
    test-a-repeated-copy-with-an-undecided-part-refuses-by-name = undecidedRepeat {
      able = "aa";
      unable = "zz";
    };
    test-a-repeated-copy-with-an-undecided-part-refuses-by-name-with-the-guards-renamed =
      undecidedRepeat
        {
          able = "zz";
          unable = "aa";
        };

    # `order` is one of two disciplines, refused by name otherwise, at the projection's root.
    test-an-unknown-order-is-refused-by-name = {
      expr = builtins.deepSeq (twoUserRunWith {
        opts.order = "postorder";
        read = p: p.aspects;
      } [ "Pplaced" ]) null;
      expectedError.msg = exactly "gen-delivery: project: order must be \"shortlex\" or \"preorder\", got \"postorder\"";
    };
    test-a-non-string-order-is-refused-by-name = {
      expr = builtins.deepSeq (twoUserRunWith {
        opts.order = 1;
        read = p: p.aspects;
      } [ "Pplaced" ]) null;
      expectedError.msg = exactly "gen-delivery: project: order must be \"shortlex\" or \"preorder\", got int";
    };

    # A value the mint refuses, written twice into one node and built apart: the two are compared, and
    # where the comparison itself fails the node's membership is refused, as `project` refuses it (README,
    # "One graph, two views").
    test-a-comparison-that-fails-refuses-the-membership-graph = {
      expr = builtins.attrNames comparisonFails.projected.membershipGraph.h.items;
      expectedError = {
        type = "Abort";
        msg = "gen-delivery test: the leaf was compared";
      };
    };
    # What an occurrence leads to is read off the relation's row; one that says nothing of it is refused where asked.
    test-a-relation-without-occurrences = {
      expr =
        let
          cutsFixture = import ./cuts-fixture.nix {
            inherit
              aspects
              doorOver
              genDelivery
              genMerge
              ;
          };
          r = cutsFixture.run {
            scopes.h = [ "a" ];
            defs = [ { a = cutsFixture.m "a"; } ];
          };
          g =
            (r.projectWith {
              instances = r.instances // {
                byNode = builtins.mapAttrs (_: row: removeAttrs row [ "occurrences" ]) r.instances.byNode;
              };
            }).membershipGraph.h;
        in
        builtins.seq (g.itemAt (builtins.head g.roots)) (g.occurrenceAt (builtins.head g.roots));
      expectedError = {
        type = "ThrownError";
        msg = exactly "gen-delivery: membershipGraph: node 'h': the instance relation says nothing of its occurrences (`byNode.h.occurrences`), which `occurrenceAt` reads. Make it with gen-aspects' `instancesFor`.";
      };
    };
    # One item is asked alone (`ci/tests/one-name-is-asked-alone.nix`), and what depends on the comparison is
    # refused there too: the second copy, and under a cut what the first one leads to, since a copy that stands
    # for both leads on from either place.
    test-a-comparison-that-fails-refuses-the-second-copy = {
      expr =
        let
          g = comparisonFails.projected.membershipGraph.h;
        in
        g.itemAt (builtins.elemAt (g.itemAt (builtins.head g.roots)).successors 1);
      expectedError = {
        type = "Abort";
        msg = "gen-delivery test: the leaf was compared";
      };
    };
    # The number of a later copy of another name waits for it too. What the failure is read beside names both
    # (`ci/tests-process.nix`, `later-number`).
    test-a-comparison-that-fails-refuses-the-number-that-waits-for-it = {
      expr =
        let
          fixture = import ./asked-alone-fixture.nix {
            inherit
              aspects
              doorOver
              genDelivery
              genMerge
              ;
          };
        in
        fixture.lastNumber;
      expectedError = {
        type = "Abort";
        msg = "gen-delivery test: the leaf was compared";
      };
    };
    test-a-comparison-that-fails-refuses-what-a-cut-first-copy-leads-to = {
      expr =
        let
          g = comparisonFailsUnderACut.projected.membershipGraph.h;
          under = k: builtins.head (g.itemAt k).successors;
          first = g.itemAt (under (under (builtins.head g.roots)));
        in
        # the copy itself is an item
        if first == null then "no item" else builtins.length first.successors;
      expectedError = {
        type = "Abort";
        msg = "gen-delivery test: the leaf was compared";
      };
    };
    test-a-comparison-that-fails-refuses-project = {
      expr = builtins.length comparisonFails.projected.nodes.h.classes.T;
      expectedError = {
        type = "Abort";
        msg = "gen-delivery test: the leaf was compared";
      };
    };
  };

  # What is no aspect, alone in the list of an aspect included by value as it is, is refused by the name of that aspect and its
  # place: with and without `instances`, with and without a declared cut key.
  flake.testsError.a-wrong-element-in-a-copy =
    let
      F = import ./cuts-fixture.nix {
        inherit
          aspects
          doorOver
          genDelivery
          genMerge
          ;
      };
      read =
        keyed: withInstances: element:
        let
          a = result.values.aspects;
          result = F.run {
            inherit keyed;
            scopes.h = [ "box" ];
            defs = [
              {
                role = F.inc [ element ];
                below = F.m "below";
                box = F.inc [ a.role ];
              }
            ];
          };
          projected = if withInstances then result.projected else result.projectWith { };
        in
        F.words (F.sort (builtins.concatMap F.marksOf projected.nodes.h.classes.T));
      ways = {
        plain = read false false;
        instances = read false true;
        key = read true false;
        key-and-instances = read true true;
      };
      text = exactly (builtins.replaceStrings [ "aspect 'a'" ] [ "aspect 'role'" ] (sealedInclude "0"));
    in
    lib.concatMapAttrs (way: of: {
      "test-a-number-${way}" = {
        expr = of 5;
        expectedError.msg = text;
      };
      "test-a-list-${way}" = {
        expr = of [ "below" ];
        expectedError.msg = text;
      };
      "test-a-name-arrives-${way}" = {
        expr = of "below";
        expected = "below";
      };
    }) ways;

  # An edit of a copy's list, of its keys or of its cuts is refused by name beside a declared cut key, in a node that has nothing
  # else at the class that is asked.
  flake.testsError.a-visible-edit-beside-a-cut-key =
    let
      F = import ./cuts-fixture.nix {
        inherit
          aspects
          doorOver
          genDelivery
          genMerge
          ;
      };
      read =
        withInstances: edit:
        let
          a = result.values.aspects;
          result = F.run {
            scopes.h = [ "box" ];
            defs = [
              {
                pack = F.inc [ "below" ];
                below = F.m "below";
                added = F.m "added";
                box = F.inc [ (a.pack // edit) ];
              }
            ];
          };
          projected = if withInstances then result.projected else result.projectWith { };
        in
        F.words (F.sort (builtins.concatMap F.marksOf projected.nodes.h.classes.T));
      text =
        what:
        exactly (
          "gen-aspects.includes (aspect 'box', include position 0): aspect 'pack' includes ${what}. "
          + "Declare the changed aspect separately, for example `aspects.fresh.nixos.marks = [ \"new\" ];`, then include `config.aspects.fresh`."
        );
      visible = text "a visible edit in a tree with a declared cut key";
      edits = {
        list-gone = {
          edit = F.inc [ ];
          msg = visible;
        };
        list-gone-and-misspelt = {
          edit = F.inc [ ] // {
            Tt.marks = [ "x" ];
          };
          msg = visible;
        };
        list-replaced = {
          edit = F.inc [ "added" ];
          msg = visible;
        };
        nested-added = {
          edit.part = F.m "part";
          msg = visible;
        };
        cuts-edited = {
          edit = F.cut [ "below" ];
          msg = text "an edit of its cuts";
        };
      };
    in
    lib.concatMapAttrs (name: e: {
      "test-${name}-plain" = {
        expr = read false e.edit;
        expectedError.msg = e.msg;
      };
      "test-${name}-instances" = {
        expr = read true e.edit;
        expectedError.msg = e.msg;
      };
    }) edits;
}
