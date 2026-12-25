# gen-delivery — THE DELIVERY-CLASS REALIZATION SURFACE.
#
# ADR-0028 rules a DELIVERY CLASS: content declared on an aspect, collected per node, and handed to
# a target-owned terminal that turns it into an artifact. This library is the surface that does
# that. It is ONE construct in two halves — the PROJECTION that discovers which keys are delivery
# classes and reshapes the flat aspect registry per node, and the FOLD that calls each class's
# terminal — and they are one because the realization predicate lives in the first half while the
# fold that trusts it lives in the second. Splitting them puts a predicate in one library and its
# only consumer in another.
#
# ── THE SUBSTRATE ARRIVES INJECTED, WHICH IS THE BOUNDARY RULE AND NOT A CONVENIENCE ──
# Only plain data crosses a gen↔gen boundary. This library takes `algebra` and `aspects` as VALUES
# and constructs inside the consumer's own evaluation; it re-exports neither, and in particular it
# republishes no gen-aspects accessor and no algebra constructor under a name of its own. The
# key-category DECLARATION reaches the predicate the same way — as an argument, never as a
# co-resident — which is why this library can read a declaration gen-aspects owns without
# gen-aspects acquiring a delivery-shaped role over the facts it publishes.
#
# `prelude` arrives the same way, and only its door constructor is read: `project` and `realize`
# take their options first, one closed set built with `prelude.door`, and their operands
# positionally after it, the subject last. An unknown option is then a refusal
# naming the door that `builtins.tryEval` catches, at the options application itself, where a
# native closed formal aborted past it.
#
# `scope` arrives the same way, as gen-assemble takes it: gen-scope's engine, the one resolution
# calculus, through which `project` runs the two receiver-rooted queries that produce each node's
# element list.
#
# ── AND THE ORDERED FOLD IS NOT WRITTEN HERE ──
# The contribution merge is `algebra.record.foldLayers`: an ordered layer list, least-specific
# first, last wins, no strength lattice, an unknown per-field strategy refused by name. That is
# already the compliant shape for an ordered fold, and it is already built. What this surface writes
# is the LAYER DECLARATION — which layers exist and in what order — and that declaration is its own
# readable artefact rather than a parameter of somebody else's fold. No `strategies` are passed: the
# default is `replace`, which is measured equal to the positional `//` chain this merge has always
# been, so the per-field knob is available and unexercised here.
#
# ── WHAT IS ABOVE THE STACK RATHER THAN A LAYER OF IT ──
# Delivery targets and terminals are framework notions: a configuration framework assembles with
# this surface, and no substrate vocabulary is defined in its terms. That is the `framework` stratum
# on the bucket's own words, and it turns on what the surface DOES — realize delivery targets by
# invoking a caller-supplied terminal — rather than on any name it carries.
#
# ── THE CONTRACT'S NAMES, EACH RESOLVED RATHER THAN PREFERRED ──
# Framework naming never becomes substrate vocabulary, so the three names the dissolving library
# carried are resolved here and not relocated:
#
#   node        was `host`. `node` is ruled substrate vocabulary — a node is a position with
#               attributes and incident labelled edges, of which a registry instance is a VIEW —
#               and the resolved instance under `bindings` is exactly that. `host` is attested in
#               the corpus only in the unrelated DSL-embedding sense ("host language"), so its
#               presence there is not support.
#   extent      was `nodes`, which collided with the ruled term above while meaning something
#               else: the field holds realized ARTIFACTS keyed by node, not nodes. The extent of a
#               predicate is the set of objects of the universe for which it holds (Gelfond &
#               Lifschitz 1988, stable model semantics), and realization is a predicate, so the set
#               of nodes it holds for is that predicate's extent. ★ PRECISELY: the field is NOT the
#               extent — it is an attrset whose SPINE is the extent. Naming a container after its
#               index set is the mirror image of the error being corrected.
#   passthrough was `osConfig`, and it takes no substrate term because none should exist for it.
#               `osConfig` is a nixpkgs/home-manager identifier: framework naming is surface
#               vocabulary at the surface and never substrate vocabulary in a contract, so the fix
#               is to stop pinning one framework's field name here. The contract carries a single
#               TARGET-OWNED passthrough channel, opaque to this surface, of which `osConfig` is one
#               framework's instance named by the consumer. The surface never reads inside it. The
#               name is minted from the ruling's own words and carries no theory citation.
#
#   selectNodes was `selectHosts`, the same substitution as `node` above applied to the formal
#               that selects the node instances; `select` is the verb gen-graph's `selectEdges`
#               already carries.
#
# `modules`, `bindings` and `name` are out of scope for the rename: the first is the module
# system's own vocabulary, the second is already the substrate's relation vocabulary, and the third
# is the member's key rather than a framework term.
{
  algebra,
  aspects,
  prelude,
  scope,
  # gen-graph: the route graph's reachability and cyclic set are its algorithms (ADR-0009), read by
  # `forward` alone.
  graph,
  # gen-identity: the one minting authority, read by `forward` for its path-context ids.
  identity,
}:
let
  # ── THE DECLARED CONTRIBUTION ORDER ──
  # An ordered list of NAMED contribution layers, least-specific first, folded in declared order.
  # The order is a PARAMETER of the realization and a declaration with a default value — never an
  # implicit one, and never derived from what kind of thing each layer is. A derivation over a
  # kind hierarchy would re-import the topology an ordered fold exists to keep out.
  #
  #   projection  the projection's own binding for the node — `{ node = <resolved instance>; }`.
  #   global      the caller's attrset, applied to every node.
  #   refinement  the caller's per-node entry, `{ <node> = <attrset>; }`.
  #
  # THE THREE ARE SEPARATE INPUTS, and that is a fix rather than a shape. They used to be two: one
  # attrset carrying both the global layer AND the per-node refinements under node-named keys,
  # disambiguated by a runtime `isAttrs` guess. The consequence was admitted in the contract's own
  # header — a node-named refinement key also rode into every node's merged bindings as a literal
  # binding, surprising whenever a formal happened to share a node name. Named layers separate the
  # two namespaces by construction, and an explicit layer list cannot even be written while one
  # layer is nested inside another.
  defaultLayerOrder = [
    "projection"
    "global"
    "refinement"
  ];

  # ── THE REALIZATION PREDICATE ──
  # ADR-0028's Rider: a delivery class realizes only on DECLARED CONTENT, never on structural
  # shape. A key of a flat-registry aspect entry is a delivery class iff BOTH:
  #
  #   1. it is DECLARED `category = "class"`, read through gen-aspects' single classification
  #      surface and never re-derived here; and
  #   2. it CARRIES CONTENT at this entry, read through gen-aspects' `hasClassContent`, the
  #      companion of `keyCategory` over the class VALUE — also never re-derived here (ADR-0012
  #      clause 2). It rejects both spellings of emptiness: `null`, gen-aspects' representable
  #      absence for a declared-but-unset class, and the FABRICATED EMPTY deferredModule
  #      `{ imports = [ ]; }`, the state the Rider's hazard turns on.
  #
  # SHAPE IS NEVER CONSULTED FOR CLASSIFICATION, and that is the whole of the fix. The predicate
  # this replaces asked whether the value was an attrset carrying an `imports` list, which is a
  # shape test wearing content's clothes. It read clean on the contentless arm only because
  # gen-aspects renders a declared-but-unset class as `null` rather than fabricating an empty
  # deferredModule — a representation choice in ANOTHER library, so the Rider was discharged by
  # coincidence and guarded by a tripwire rather than held by construction. And on a second arm it
  # was simply wrong: a key declared `category = "channel"` rides its value VERBATIM, so a channel
  # carrying a module — the cross-framework exchange payload the category exists for — was
  # projected as a delivery class and had its terminal called. A facet declared with a permissive
  # option type does the same. Limb 1 closes both; limb 2 closes the contentless arm independently
  # of how gen-aspects chooses to represent absence.
  deliveryClassesOf =
    cnf:
    let
      category = aspects.keyCategory cnf;
    in
    entry:
    builtins.filter (k: category k == "class" && aspects.hasClassContent entry.${k}) (
      builtins.attrNames entry
    );

  # THE DECLARATION INPUT'S ABSENCE IS A REFUSAL, and the KEY-level absence is not — the two go
  # opposite ways and collapsing them is the harmful reading. Constructed with no category source
  # this surface has nothing to read a declaration from, and the only thing left to fall back on is
  # the shape test being removed, so it refuses by name. A KEY whose category is `null` is the
  # ordinary, ubiquitous state of a nested aspect — gen-aspects documents `null` as its answer for
  # an unregistered key and a consumer's typo gate is built on exactly that — so an undeclared key
  # is simply not a delivery class and nothing throws. The refusal that IS owed for an unrecognised
  # key IN THE CATEGORY DECLARATION (`cnf`) already exists upstream, at schema construction; an
  # undeclared key in an aspect BODY is outside it: it is a nested aspect, declared by use. A per-key
  # refusal here would throw on every nested aspect in the corpus.
  requireCnf =
    cnf:
    if cnf != null then
      cnf
    else
      throw "gen-delivery: project: no category source — `cnf` is required and has no default. The realization predicate reads the key-category declaration; with none it could only fall back to a structural shape test.";

  # `dedup` — order-preserving unique over a string list, builtins-only (listToAttrs collapses dups).
  dedup =
    xs:
    builtins.attrNames (
      builtins.listToAttrs (
        map (x: {
          name = x;
          value = null;
        }) xs
      )
    );

  # ── THE INCLUDE CLOSURE'S REFUSALS ──
  # Rendered from named bindings, so the `testsError` cells hold each one to its subject. Every one
  # replaces an arm that used to drop something with no message (ADR-0025 item 1).
  memberNotIdentifierRefusal =
    node: k:
    "gen-delivery: project: node '${node}' lists a member that is not an aspect identifier (a "
    + "${builtins.typeOf k}); a member is named by its aspect's key";
  memberUnknownRefusal =
    node: k:
    "gen-delivery: project: node '${node}' names aspect '${k}' as a member, and no aspect has that key";
  # The local keys above `k`, outermost first: `a/b/c` gives `a` and `a/b`.
  keysAbove =
    k:
    let
      segs = builtins.filter builtins.isString (builtins.split "/" k);
    in
    builtins.genList (
      n: prelude.concatStringsSep "/" (builtins.genList (builtins.elemAt segs) (n + 1))
    ) (builtins.length segs - 1);
  # Inline content names its node and then the aspect it was written in (`host`); `at` is the
  # position path from that aspect, the coordinate its author wrote.
  inlineIn = id: host: if id == host then "" else ", inline content of aspect '${host}',";
  foreignIncludeRefusal =
    id: host: at: ref:
    "gen-delivery: project: aspect '${id}'${inlineIn id host} includes at position ${at} a reference into origin "
    + "'${prelude.concatStringsSep "/" ref.origin}', which this tree does not hold; project delivers "
    + "only what it can reach, so federate the trees first";
  # gen-aspects' `sealed` site: an include element that is neither a reference nor inline aspect
  # content. A guard there (inline, or a named guard included by value) has no declaration id, so the
  # producer can mint no instance of it (identity design G5); any other value there (a list, a
  # number, as a fired term can give) is no aspect at all.
  sealedIncludeRefusal =
    id: host: at:
    "gen-delivery: project: aspect '${id}'${inlineIn id host} carries at include position ${at} an element that is "
    + "neither a reference to an aspect nor inline aspect content: a guard there is not a declared "
    + "aspect, so the instance relation can hold no instance of it (declare it as a named aspect and "
    + "include it by key), and any other value (a list, a number) is not an aspect";
  # A class function that cannot be delivered where it stands: its own slot refuses, so its class alone does, and only
  # where the class still holds the slot.
  stuckFunctionRefusal =
    id: host: class:
    "gen-delivery: project: aspect '${id}'${inlineIn id host} has a function at class key '${class}' that cannot be "
    + "delivered here: it stands beside a guard or a context function of the same aspect, or in an aspect that only "
    + "such a one lists. Write its content in a context function of its own, `{ host, ... }: { ${class} = ..; }`";
  # A class value copied from the aspect that wrote a function at it, without the function (`functionFor`).
  leftFunctionRefusal =
    id: host: class: source:
    "gen-delivery: project: aspect '${id}'${inlineIn id host} copies a class value of aspect '${source}' that a function "
    + "at class key '${class}' stands in, and nothing here brings that function: it lies in the `includes` of the aspect it "
    + "was written in. Copy the class value and `includes` together, in one definition and under the same class key "
    + "(`inherit (config.aspects.<name>) ${class} includes`), or list the aspect";
  # A reached parametric node is delivered through its instances (ADR-0010 section 4(a)), and is no
  # edge where the relation DECLINED it (its condition resolved FALSE there). A first-order guard the
  # relation neither lists nor declined in a handed scope is undecided there, and refuses.
  undecidedReachRefusal =
    node: id: inst:
    "gen-delivery: project: node '${node}' reaches parametric aspect '${id}'"
    + (if inst == null then "" else " inside instance '${inst}'")
    + ", and the instance relation neither lists an instance of it there nor declined it: either the "
    + "relation never walked it there (it was minted over other members or another tree than project "
    + "reads), or its condition read a coordinate the scope does not supply under the open world "
    + "(declare the coordinate set to make that absence FALSE)";
  noInstanceRefusal =
    node: id: inst:
    "gen-delivery: project: node '${node}' reaches parametric aspect '${id}'"
    + (if inst == null then "" else " inside instance '${inst}'")
    + ", and the instance relation holds no instance of it there; project reads instances, it never mints them";
  edgeVertexRefusal =
    scope: iid:
    "gen-delivery: project: the instance relation's edge from '${scope}' names instance '${iid}', which it holds no vertex for";
  edgeAspectRefusal =
    scope: a: iid:
    "gen-delivery: project: the instance relation's edge from '${scope}' lists instance '${iid}' under aspect '${a}', and it does not instantiate '${a}'";
  # The view's malformed shapes, each read where O's edges read it.
  edgesNotAttrsRefusal =
    scope: v:
    "gen-delivery: project: the instance relation's edges from '${scope}' must be an attrset { <aspect> = [ <instance id> ]; }, got ${builtins.typeOf v}";
  edgeListNotListRefusal =
    scope: a: v:
    "gen-delivery: project: the instance relation's edges from '${scope}' under aspect '${a}' must be a list of instance ids, got ${builtins.typeOf v}";
  edgeIdNotStringRefusal =
    scope: a: v:
    "gen-delivery: project: the instance relation's edge from '${scope}' under aspect '${a}' names an instance with a value of type ${builtins.typeOf v}, not an instance id (a string)";
  vertexNotRecordRefusal =
    iid:
    "gen-delivery: project: the instance relation's vertex '${iid}' is not an attrset carrying an attrset `entry`";
  instancesShapeRefusal = "gen-delivery: project: instances must be gen-aspects' instance relation { vertices; instantiates; reaches; arrives; nestedAt; recordsAt; recordOf; placedAt; declined = { reaches; arrives; nestedAt; }; containment; innermost; }, each an attrset";
  declinedNotListRefusal =
    scope: v:
    "gen-delivery: project: the instance relation's declined aspects at '${scope}' must be a list of aspect ids, got ${builtins.typeOf v}";
  # The membership query's answers are the order query's vertex set, and both read one materialised
  # projection, so a vertex one holds and the other does not is a relation that lists an edge the
  # declared include sites never reach (first arm), or a declared include site leading to a vertex
  # the membership query withholds (second arm; unreachable while `marks` is empty).
  projectionParityRefusal =
    node: v: inQuery:
    "gen-delivery: project: node '${node}' "
    + (
      if inQuery then
        "reaches '${v}' through the instance relation's edges, and its declared include sites never reach it: the relation was minted over other members or another tree than project reads"
      else
        "delivers '${v}' in declared order, and the receiver-rooted query never reaches it"
    );
  # Both sides are named "land in" because the identity side was not sent by any entry.
  deliveryCollisionRefusal =
    node: dc: authored:
    "gen-delivery: project: authored classes ${prelude.concatStringsSep ", " authored} at node "
    + "'${node}' land in one delivery class '${dc}' under deliveryClasses; their contents would merge "
    + "in one terminal";

  # `projectNodes` — the node-keyed reshape of the aspect facts. For each node instance, gather the
  # deferredModules of each class across the INCLUDE CLOSURE of the aspects the node declares
  # membership in (`node.aspects`). `nodes` is the checked result of the caller's `selectNodes`
  # (see `project`). Yields
  #   { <node> = { bindings = { node = <resolved instance>; }; classes = { <delivery class> = [ <deferredModule> ]; };
  #                elementIds = { <delivery class> = [ <id or null> ]; }; }; }
  # PURE — no nixpkgs; the deferredModules stay unforced (opaque) until the terminal imports them.
  #
  # ── WHAT WAS DELIVERED IS NAMED BESIDE IT ──
  # Delivery is a relation, node delivers element, where an element is a named aspect or an instance
  # vertex (ADR-0010 §4(a); ADR-0012: one graph, two node kinds). `classes` is its positional
  # projection onto content and `elementIds` its projection onto identity: both read one list of
  # reached elements (ADR-0012 clause 2, one list, two materialised views), so their keys and
  # positions agree by construction. A named aspect's id is its facts id, an instance's its vertex id
  # (each fan-out sibling its own), and inline content's its anonymous declaration's:
  # `null` only for inline content that is no node, whose key is an address, never a name. One
  # vertex two nodes reach is one id in both lists. `realize` reads neither.
  #
  # ── CONTENT IS COLLECTED BY AUTHORED CLASS AND KEYED BY DELIVERY CLASS ──
  # `deliveryClasses.<node>.<authored class>` names the delivery class that authored class's list
  # is keyed under at that node; an absent entry is the identity. One authored class's list moves
  # whole, in closure order, so the map readdresses content and never reorders or splits it. Two
  # authored classes with content landing in one delivery class would merge in one terminal, so
  # that refuses by name. The refusal reads content, so it sits on the node's `classes` spine (the
  # owner of the merge, as `_addressedNodesCheck` sits on its class's), never on the node entry: a
  # `bindings` read forces no closure.
  #
  # ── THE CLOSURE IS A RECEIVER-ROOTED QUERY, AND gen-aspects STATES ONLY ITS FACTS ──
  # ADR-0010 section 1: a collector is a receiver-rooted query over the aspect graph. It is rooted at
  # the node's members, in declared order, and follows gen-aspects' published `includeSitesOf`
  # breadth-first, first reach (gen-scope `resolve`'s answer order; a default, reversible):
  #
  #   local    the target node, delivered once however many paths reach it (a diamond is two
  #            edges to one node; an include cycle between named aspects terminates);
  #   content  inline content written at the include position (an aspect literal, or the part
  #            `aspectType` coerces a split definition into), delivered AT ITS POSITION, and its own
  #            sites followed the same way: an anonymous declaration (a site with a `target`) as the
  #            node it is, deduplicated by id; content that is no node by its address;
  #   foreign  refused by name: a reference into a tree this one does not hold;
  #   sealed   refused by name: parametric content with no declaration id.
  #
  # TWO STRATA, both receiver-rooted queries through gen-scope's `resolve`:
  #   M  membership: one lifted graph per call, shared by every receiver
  #      (`(members | reaches) (includes | nested)*`). Its answers, read as a set, are the node's
  #      projection S, materialised before O exists (ADR-0019's ordering input; ADR-0033 strata).
  #   O  order: one scope per receiver, the include graph induced on S plus the content positions
  #      that are no node, its edges the successor rule below (`members` at the root, `includes`
  #      elsewhere, `members includes*`). Its first-reach answers ARE the element list.
  # S decides no edge's existence: an edge of O leaving S refuses by name (THE PROJECTION-PARITY
  # DOOR), and a vertex of S that O never reaches refuses too.
  #
  # ── A PARAMETRIC NODE IS DELIVERED THROUGH ITS INSTANCES (ADR-0010 §4(a); van Antwerpen 2018 §2.5) ──
  # A guard leaf is never an item: its declaration's members exist only where its condition
  # holds, so a static descent through it would deliver them unconditionally. Where it is reached it is
  # replaced by the instances the caller's materialised relation (`instances`, gen-aspects'
  # `instancesFor`) lists at the reaching scope: `reaches.<node>.<id>` for the projected node,
  # `nestedAt.<node>.<iid>.<id>` inside an instance read at that node (a nested
  # include fans out at the meet of its vertex and the reading node, so its edges are per node). An instance item delivers the vertex's `entry` (σ applied
  # per field by the producer) and follows that entry's own `includes`. `instantiates.<iid> == [ id ]`
  # is a well-formedness check that the producer's grouping agrees with the `I` edge; it is not a
  # member resolution. A static node is always reached at node scope, wherever it is reached from.
  #
  # THE EMPTY REACH, THREE ARMS. The relation publishes beside its edges the walked
  # guards whose condition was decided FALSE (`declined.reaches.<node>`,
  # `declined.nestedAt.<node>.<iid>`). A
  # reach that lists no instance, in a scope whose edge entry is present:
  #   1. the id is declined there: NO ITEMS. ADR-0019: an includeIf that resolves off is
  #      indistinguishable from an edge that never existed;
  #   2. otherwise, a first-order guard (it has a `condition`): the undecided door. The relation
  #      neither decided it TRUE nor FALSE there: it never walked it (a scope handed without that
  #      member, or a relation over another tree), or the evaluator refused its condition (R: `has`
  #      over a coordinate the scope lacks under the open world);
  #   3. otherwise, and wherever the scope's entry is absent (no `instances`, a node missing from
  #      `reaches`, an instance missing from the node's `nestedAt`) or the id is a guard carrier (it admits every
  #      tuple): the no-instance door.
  # `declined` selects between "no items" and "refuse" and nothing else: it is never folded, counted
  # or ordered, so `project`'s output stays a function of the reached declarations. `project`
  # evaluates no condition.
  #
  # THE CALLER'S OBLIGATION. The relation must be minted over the same `values.aspects` and `cnf`,
  # the same members, the same sources, and the same `containment` (one-step, with its argument
  # bindings) that `project`'s nodes stand for. `project`
  # detects a member the scope omitted and an id the relation's tree never walked (both arm 2), and an
  # edge `reaches.<node>` lists for an aspect the node's include sites never reach (the parity door). It
  # cannot detect (i) a wrong source or containment record: it never sees a source, and it carries
  # `containment` and `innermost` to `forward` unchecked against the nodes (den-hoag-esbvg §2.6's caller
  # obligation), so a FALSE there is genuine for what was handed; (ii) a relation over another tree that walks the same id and decides
  # it FALSE; (iii) for a TRUE reach, a relation over another tree, which delivers that tree's content.
  # An instance id names its declaration and formals, never class content. Under a declared
  # coordinate set, (i) and (ii) deliver nothing at rc 0.
  #
  # A node's key is its id, and so is an anonymous declaration's (gen-aspects' facts node for
  # static content, `<iid>/includes/<i>` for an applied body's): inline content is
  # delivered as the node it is. An inline site that is no node (a named element, content past the
  # depth budget) keys `[ anchor ] ++ positionPath`, an ADDRESS into the anchor node's published
  # declaration and never a name for the content: it is generated exactly once (in the one content tree
  # holding that position), so it never decides a merge, it is rendered only inside a refusal, and
  # it never leaves this function. The classification is gen-aspects'
  # (`resolve`), read here and never re-run. A member is an identifier, resolved through the
  # facts' key→id relation (`nodeIdOf`), never by re-rendering the id.
  projectNodes =
    cnf: facts: deliveryClasses: instances: order: nodes: values:
    let
      # Bound once: each `aspects.keyCategory cnf` application re-runs gen-aspects' whole cnf door.
      classesOf = deliveryClassesOf cnf;
      # An applied instance body's sites, its anonymous content keyed under the instance id and each
      # named value keyed by its own sighting (gen-aspects `includeSitesOfInstance`).
      sitesOfInstance =
        let
          classified = aspects.includeSitesOfInstance cnf (values.aspects or { }) instances;
          # once per instance, for every reader
          known = builtins.mapAttrs (iid: _: classified iid) (instances.vertices or { });
        in
        iid: known.${iid} or (classified iid);
      at = pos: prelude.concatStringsSep "." (map toString pos);

      memberId =
        node: k:
        if !builtins.isString k then
          throw (memberNotIdentifierRefusal node k)
        else
          facts.nodeIdOf.${k} or (
            # A key above `k` that throws refuses with its own error: whether `k` exists is unknown.
            if builtins.all (above: builtins.seq (idAbove node k above) true) (keysAbove k) then
              throw (memberUnknownRefusal node k)
            else
              null
          );
      idAbove =
        node: k: above:
        builtins.addErrorContext
          "gen-delivery: project: node '${node}' names aspect '${k}' as a member, which lies below `${above}`"
          (facts.nodeIdOf.${above} or null);

      # `inst` is the reaching scope: null for the projected node, else the enclosing instance id. An
      # instance item's key is `[ <iid> ]`, a key space distinct from facts ids (`aspect-instance:`).
      nodeItem = id: {
        key = [ id ];
        inherit id;
        pos = [ ];
        inst = null;
      };
      # The instances listed at `(scope, id)`, each checked against the vertex it names and its `I`
      # edge. An empty reach takes THE EMPTY REACH's three arms: declined (in a present edge entry)
      # delivers nothing, a first-order guard (gen-aspects' `termGuard`: it has a `condition`) in a
      # present entry refuses as undecided, and anything else by the no-instance door.
      # The nested edges a node reads are the relation's edges AT that node (gen-aspects `nestedAt`:
      # a nested include fans out at the meet of its vertex and the reading node).
      # What arrives below a content at a node. Delivery follows contents; the records are read for `recordIds` alone.
      # the records of an instance, or the places of a plain part (null: the node itself)
      recordsOf =
        n: id: instances.recordsAt.${n}.${id} or (map (x: x.record) (instances.placedAt.${n}.${id} or [ ]));
      nestedOf = nodeName: v: instances.arrives.${nodeName}.${v} or null;
      declinedIn = nodeName: v: instances.declined.arrives.${nodeName}.${v} or [ ];
      instancesAt =
        nodeName: inst: id:
        let
          scope = if inst == null then nodeName else inst;
          edges = if inst == null then instances.reaches.${nodeName} or null else nestedOf nodeName inst;
          ids = if edges == null then null else edges.${id} or null;
          declined =
            if inst == null then
              instances.declined.reaches.${nodeName} or [ ]
            else
              declinedIn nodeName inst;
        in
        if edges != null && !builtins.isAttrs edges then
          throw (edgesNotAttrsRefusal scope edges)
        else if ids != null && !builtins.isList ids then
          throw (edgeListNotListRefusal scope id ids)
        else if ids == null || ids == [ ] then
          if !builtins.isList declined then
            throw (declinedNotListRefusal scope declined)
          else if edges != null && builtins.elem id declined then
            [ ]
          else if edges != null && facts.nodeData.${id} ? condition then
            throw (undecidedReachRefusal nodeName id inst)
          else
            throw (noInstanceRefusal nodeName id inst)
        else
          map (
            iid:
            let
              v = instances.vertices.${iid};
            in
            if !builtins.isString iid then
              throw (edgeIdNotStringRefusal scope id iid)
            else if !(instances.vertices ? ${iid}) then
              throw (edgeVertexRefusal scope iid)
            else if !(builtins.isAttrs v && builtins.isAttrs (v.entry or null)) then
              throw (vertexNotRecordRefusal iid)
            else if (instances.instantiates.${iid} or null) != [ id ] then
              throw (edgeAspectRefusal scope id iid)
            else
              instItem iid
          ) ids;
      instItem = iid: {
        key = [ iid ];
        id = iid;
        pos = [ ];
        inst = iid;
      };
      # Every reach of a node routes here: a static node is an item at node scope, a parametric one
      # is its instances at the reaching scope, or a refusal.
      reach =
        nodeName: inst: id:
        if aspects.isGuardLeaf facts.nodeData.${id} then
          instancesAt nodeName inst id
        else
          [ (nodeItem id) ];
      # An item's coordinates. `anchor` is the node (or instance) whose value `pos` indexes into
      # (`contentOf`); `host` is the node or instance its content was written in, and `base` the
      # anchor's include path from there, so a refusal reads the position its author wrote.
      anchorOf = item: item.anchor or item.id;
      hostOf = item: item.host or item.id;
      # Where an item's value is written: the declaration (or instance) holding it and the include
      # path to it. A named value's node stands for every sighting in the fleet; its value is read
      # at the receiver's own.
      writtenAt =
        item:
        item.src or {
          anchor = anchorOf item;
          inherit (item) pos;
          host = hostOf item;
          base = baseOf item;
        };
      baseOf = item: item.base or [ ];
      itemSites =
        item:
        # Inside a named value, the sites of the copy written here, never those of its class's node.
        if item.pos != [ ] || item ? sites then
          item.sites
        else if item.inst != null then
          sitesOfInstance item.inst
        else
          facts.includeSitesOf.${item.id};
      # The item content site `i` of `item` holds, carrying the host and position its refusals name.
      contentItem =
        item: i: site:
        let
          pos = item.pos ++ [ i ];
          src =
            let
              w = writtenAt item;
            in
            w // { pos = w.pos ++ [ i ]; };
          addr = "${item.inst}" + builtins.concatStringsSep "" (map (j: "/includes/${toString j}") pos);
          # A LAZY ID: an applied named content item a receiver holds alone at its §2 key is named by its
          # structural address (`reachedBy`), so projecting its content forces no class id and no digest;
          # its id is read only by `elementIds` (`cid`) or where a second sighting at its key needs it.
          lazy = item.inst != null && (item.S or null) != null && item.S ? ${addr};
          # THE OCCURRENCE KEY. A named value's item is keyed `[ "@" <name and its position> <n> ]`: the
          # receiver's `n`-th delivered copy of it (`tableFor` counts), and content below it by the index
          # path under that. It reads no class id, which another node's values can move.
          k2 =
            if !(site ? target) then
              null
            else if item.inst == null then
              (if isClass.${site.target} or false then k2OfId site.target else null)
            else
              (site.info or { }).k2 or null;
          below = item ? k2 || item ? under;
          occurrence =
            if k2 != null then
              {
                inherit k2;
                key = [
                  "@"
                  k2
                  0
                ];
              }
              // (if below then { inherit within; } else { })
            else if below then
              {
                under = item.k2 or item.under;
                key = item.key ++ [ i ];
                inherit within;
              }
              // (if item ? copy then { inherit (item) copy; } else { })
              // (if item ? also then { inherit (item) also; } else { })
            else
              { };
          # The places of the named copies this position is written inside, outermost first.
          within = (item.within or [ ]) ++ (if item ? k2 then [ (placeOf item) ] else [ ]);
        in
        if item.inst == null && site ? target && facts.nodeData ? ${site.target} then
          # A static anonymous declaration is a node: reached, and delivered, as one. A named one is
          # its class's node, delivered with the value written here.
          nodeItem site.target
          // (
            if isClass.${site.target} then
              { sighting = true; }
            else
              {
                host = hostOf item;
                base = baseOf item ++ pos;
              }
          )
          // (if isClass.${site.target} || item ? src then { inherit src; } else { })
          // (if inClass.${site.target} then { inherit (site) sites; } else { })
          // occurrence
        else
          # An applied body's content (its id instance-relative), or an inline position that is no
          # node (no `target`: a named element, content past the depth budget), which keeps its
          # address and whose own sites refuse where read.
          let
            nm = if lazy then addr else site.target or null;
          in
          {
            key = if site ? target then [ nm ] else [ (anchorOf item) ] ++ pos;
            id = nm;
            cid = site.target or null;
            # no node: told by the site, never by the id
            free = !(site ? target);
            S = item.S or null;
            anchor = anchorOf item;
            host = hostOf item;
            base = baseOf item;
            inherit (item) inst;
            inherit pos;
            inherit (site) sites;
          }
          // (if item ? src then { inherit src; } else { })
          // (
            if !lazy && item.inst != null && site ? target && isClass.${nm} or false then
              {
                sighting = true;
                inherit (site.info) digest;
              }
            else
              { }
          )
          // occurrence;
      # The successor rule, in site order: O's `includes` edges.
      succ = succAmong null;
      # the successors at the sites `among` admits, every site where it is null
      succAmong =
        among: nodeName: item:
        builtins.concatLists (succBySite among nodeName item);
      # the same, one list per site
      succBySite =
        among: nodeName: item:
        prelude.imap0 (
          i: site:
          if among != null && !(among site) then
            [ ]
          else if site.kind == "local" then
            # what a kept copy leads to here, for all its copies (`tableFor`)
            item.parts.${site.target} or (reach nodeName item.inst site.target)
          else if site.kind == "content" then
            [ (contentItem (item // { S = item.S or reachedByOf.${nodeName}; }) i site) ]
          else if site.kind == "sealed" && stuckAt item i != null then
            [ ]
          else if site.kind == "nested" then
            let
              ids = innerIds nodeName item.inst site;
            in
            if ids != [ ] then
              map instItem ids
            else if innerDeclined nodeName item.inst site then
              [ ]
            else
              siteRefusal item i site
          else
            siteRefusal item i site
        ) (itemSites item);
      # The slot of the class function at include position `i` of an item, null where the element is none. Only where a
      # priority on `includes` outranks the function in the list it was written beside: there an aspect used to be
      # delivered without it, so its slot decides, and a copy that brought no slot is dropped. Anywhere else the element
      # refuses the reader, as any guard with no declaration does.
      stuckAt =
        item: i:
        let
          e = builtins.elemAt (contentOf item).includes i;
        in
        if isOutranked e then e.meta.holds else null;
      isOutranked = e: e ? meta && e.meta.holds.outranked or false;
      # What stands in the slot of a class function that cannot be delivered: a module for this node, or for each
      # descendant of it, that gen-aspects would mint the function for (`mintsAt`). It calls the function with the module
      # arguments the slot is handed and refuses every value whose place among the definitions could matter (`refusing`).
      # With no such reader there is no module.
      standIns =
        why: nodeName: item: elem: a:
        let
          reads = elem.meta.holds.reads or { };
          needs = builtins.filter (k: !reads.${k}) (builtins.attrNames reads);
          formals = if item.inst == null then { } else instances.vertices.${item.inst}.formals;
          tuples = instances.supplies.${nodeName};
          self = builtins.head tuples;
          given =
            if builtins.all (k: self.keys ? ${k} || formals ? ${k}) needs then
              [ self ]
            else
              builtins.filter (
                t: builtins.all (k: t.keys ? ${k}) needs && builtins.all (k: reads ? ${k}) t.levels
              ) (builtins.tail tuples);
          standIn =
            v:
            let
              ty = v._type or null;
            in
            if builtins.isAttrs v && ty == "if" then
              if v.condition then standIn v.content else { }
            else if builtins.isAttrs v && ty == "merge" then
              { imports = map standIn v.contents; }
            else if builtins.isAttrs v && v ? __lift then
              {
                # the target's own options, to know where a value of the function's would stand (`refusing`)
                __functionArgs = v.__functionArgs // {
                  options = false;
                };
                __functor = _: args: refusing why (args.options or null) (v.__functor v args);
              }
            else
              refusing why null v;
        in
        # a relation that does not say what it supplies rules nothing out
        if !(instances ? supplies && instances.supplies ? ${nodeName}) then
          [ (throw why) ]
        else
          prelude.optional (given != [ ]) declarations.module
          ++ map (t: standIn ((t.fire formals elem).${a} or null)) given;
      # What the target declares, option names and types and nothing else, asked once for all the functions that stand in
      # it: `getSubOptions` evaluates a submodule anew for each that asks. For those that
      # cannot be asked where they stand (`inside`). It is among the target's own module options, which no configuration
      # shows, as the default of an option that nothing sets, so it waits for no definition.
      declarations = rec {
        key = "gen-delivery:declarations";
        module = {
          __functionArgs.options = false;
          __functor = _: args: {
            inherit key;
            options._module.${key} = {
              _type = "option";
              internal = true;
              visible = false;
              default = declared true args.options;
            };
          };
        };
        # `sure`: whether the types are the ones the target has. Within a submodule that is not, nothing is: its options may
        # have been written with its `name`.
        declared =
          sure: o:
          if o._type or null == "option" then
            {
              inherit (o) _type type;
              at = {
                kept = false;
                inherit sure;
                parts = partsOf sure o.type;
              };
            }
          else
            builtins.mapAttrs (_: declared sure) o;
        partsOf =
          around: t:
          let
            sure = around && fixed t;
          in
          builtins.mapAttrs (_: partsOf around) (t.nestedTypes or { })
          // {
            inherit sure;
            options = builtins.mapAttrs (_: declared sure) (t.getSubOptions [ ]);
          };
        # Whether a submodule declares the same whatever its `name` and `config`: no module of it is a function, or a file
        # that may hold one.
        fixed =
          t:
          let
            plain = m: builtins.isAttrs m && !(m ? __functor) && builtins.all plain (m.imports or [ ]);
            modules = t.getSubModules or null;
          in
          modules != null && builtins.all plain modules;
      };
      # A module with every value it defines refused, but for those whose place says nothing (`free`), and its shape as it
      # was: the conditions stand, unread, over the same option names, so a definition that does not count refuses nothing,
      # nor does an option the module does not define.
      # `opts` are the target's options. A module system looks at a value to see its priority, so where the target takes
      # a definition with a priority (at an option, and below one as its type says) the refusal stands under the priority
      # the value had, and one that is outranked refuses nothing. Anywhere else it is bare: a type that does not look into
      # its value, as `attrs`, would hand the wrapper on. An empty list is kept, as an empty set is.
      refusing =
        why: opts:
        let
          plain = v: builtins.isAttrs v && !(v ? _type) && !(v ? __functor) && v.type or null != "derivation";
          isOption = o: builtins.isAttrs o && o._type or null == "option";
          declared = opts._module.${declarations.key}.default or opts;
          child = o: k: if builtins.isAttrs o then o.${k} or null else null;
          # `o`: what the target declares where `v` stands (`declarations`), an option, a set of options, or null. `live`:
          # the same as the target evaluates it, with its definitions, or null where they cannot be seen. `below`: whether `v`
          # stands below an option. There a merge put in the place of a type's own may hand the value on, and one that needs
          # no wrapper is left as it is (`bare`); at an option itself the module system always takes the wrapper off.
          value =
            below: live: o: v:
            let
              ty = if builtins.isAttrs v then v._type or null else null;
              held =
                if isOption o then inside (o.at or own) live o.type v.content else value below null null v.content;
              placed = held._type or null == "order";
            in
            if v == [ ] then
              v
            else if ty == "if" then
              v // { content = value below live o v.content; }
            else if ty == "merge" then
              v // { contents = map (value below live o) v.contents; }
            else if ty == "override" && builtins.isAttrs o && !(isOption o) then
              value below live o (under v v.content)
            # an order below a priority is the option's too
            else if ty == "override" && builtins.isAttrs v.content && v.content._type or null == "order" then
              v // { content = value below live o v.content; }
            else if ty == "override" then
              v // { content = held; }
            else if ty == "order" then
              v
              // {
                priority = if placed then held.priority else v.priority;
                content = if placed then held.content else held;
              }
            else if below && isOption o && (o.at or own).sure && bare o.type v then
              v
            else if isOption o then
              {
                _type = "override";
                priority = 100;
                content = inside (o.at or own) live o.type v;
              }
            else if plain v then
              names below null own live o v
            else
              throw why;
          # A priority round a set of names, a whole module or a set of options, stands at each of them, as the module
          # systems read it (`pushDownProperties`). A refusal has its own priority under it and no second one.
          under =
            o: c:
            let
              ty = if builtins.isAttrs c then c._type or null else null;
            in
            if ty == "merge" then
              c // { contents = map (under o) c.contents; }
            else if ty == "if" || ty == "override" then
              under o (under c c.content)
            else if plain c then
              builtins.mapAttrs (_: x: o // { content = x; }) c
            else
              throw why;
          # How a type is reached. `kept`: not built anew by the reader (`mergesItself`). `sure`: it is the target's own type;
          # what a submodule says of itself in advance (`declarations`) may hang on its `name` or `config`. `parts`: what the
          # types it is made of declare, or null.
          own = {
            kept = false;
            sure = true;
            parts = null;
          };
          # `other`: the type that takes the names the set of options `o` does not declare, or null, and how it is reached
          names =
            below: other: at: live: o:
            builtins.mapAttrs (
              k: v:
              if child o k != null then
                value below (child live k) o.${k} v
              else if other == null then
                value below null null v
              else
                (inside at null other { ${k} = v; }).${k}
            );
          # A type keeps its name when its merge is replaced, and such a merge may hand a definition on as it is. No merge
          # is run to find out. A type's own is written in the file the type is made in, and nixpkgs' `mkOptionType`, which
          # writes a caller's merge there too, is told by what only the constructor of a type with parts states.
          written =
            t:
            let
              fileOf = k: (builtins.unsafeGetAttrPos k t).file or null;
            in
            fileOf "merge" != null && fileOf "merge" == fileOf "_type";
          # The reader builds an option's type with a module set anew, and what `attrsOf` and `nullOr` hold with it: a merge
          # put in its place is gone then, and gen-merge writes its own there. `kept`: the type is reached another way,
          # below an `either` or as a freeform type, and is as its author left it.
          mergesItself =
            kept: t:
            let
              f = t.functor or { };
              payload = f.payload or null;
            in
            if t ? mergeDefs then
              builtins.isAttrs t.mergeDefs && (!(builtins.isFunction (t.merge or null)) || written t)
            else
              (written t || !kept && (t.getSubModules or null) != null)
              && (payload ? elemType || payload ? modules || f ? wrappedDeprecationMessage);
          # A type of nixpkgs without parts whose merge asks for equal definitions, or is an `or`: a derived one (`port`,
          # `addCheck`) names it in its functor. Its merge is the very one of the type its functor leads back to; a
          # function equals only itself.
          equates =
            t:
            let
              f = t.functor or { };
              n = f.name or null;
              like = if builtins.isFunction (f.type or null) then f.type f.payload else f.type or null;
              merge = builtins.intersectAttrs { merge = null; };
            in
            if n == "strMatching" then
              written t && f.payload or null ? pattern
            else
              builtins.elem n [
                "anything"
                "bool"
                "boolByOr"
                "enum"
                "float"
                "int"
                "nonEmptyStr"
                "path"
                "singleLineStr"
                "str"
              ]
              && builtins.isAttrs like
              && merge t == merge like;
          # Whether the order of the definitions says nothing where `v`, no set, list or function, is one of them: the type
          # takes equal ones alone. `known`: `v` is what this type merges, not what it is made from.
          free =
            known: t: v:
            let
              name = t.name or null;
              part = s: known && !(s.check v) || free known s v;
            in
            if t._protoLeafMerge or false then
              !(t ? mergeDefs) && written t
            else
              equates t
              ||
                mergesItself true t
                && (
                  if name == "nullOr" then
                    known && v == null || free known t.nestedTypes.elemType v
                  else if t ? nestedTypes.left then
                    part t.nestedTypes.left && part t.nestedTypes.right
                  else
                    name == "coercedTo" && free false t.nestedTypes.finalType v
                );
          single = v: !(builtins.isAttrs v || builtins.isList v || builtins.isFunction v);
          # Whether equal ones may differ all the same, so that the place counts below nixpkgs: a text by its context, a float
          # from an int, and what a text is made from. gen-merge's own types join the contexts.
          differs =
            t: v:
            builtins.isString v
            || builtins.isFloat v
            || t.name or null == "coercedTo"
            || t.name or null == "nullOr" && differs t.nestedTypes.elemType v
            || t ? nestedTypes.left && (differs t.nestedTypes.left v || differs t.nestedTypes.right v);
          bare = t: v: single v && free true t v && (t._protoLeafMerge or false || !(differs t v));
          # whether the function's definition is the only one that counts at an option
          alone = live: live ? definitionsWithLocations && builtins.length live.definitionsWithLocations == 1;
          # Such a value as the function wrote it, for the type to merge. nixpkgs keeps the first of its equal definitions,
          # and two equal texts may carry different contexts: the function's stands last, and is refused where its context
          # is not the first one's, or cannot be compared.
          last = 1000000000;
          handOn =
            live: v:
            let
              first = builtins.head live.definitionsWithLocations;
              same =
                if !(live ? definitionsWithLocations) then
                  !(builtins.hasContext v)
                else if first.orderPriority or first.priority or null == last then
                  !(builtins.hasContext v) || alone live
                else
                  first.value != v || builtins.getContext first.value == builtins.getContext v;
            in
            if builtins.isBool v || v == null then
              v
            else
              {
                _type = "order";
                priority = last;
                content = if !(builtins.isString v) || same then v else throw why;
              };
          isCode = m: builtins.isFunction m || builtins.isAttrs m && m ? __functor;
          isFile = m: builtins.isPath m || builtins.isString m && builtins.substring 0 1 m == "/";
          # Whether a set given to the submodule `t` is a module, with `config` and `imports` of its own, as in nixpkgs'
          # `submoduleWith`. In `submodule`, and in gen-merge's, it holds definitions alone.
          holdsModules = t: !(t ? mergeDefs) && t.functor.payload.shorthandOnlyDefinesConfig or false != true;
          # A property below the outermost one of such a set stands round its names: `users.x = mkForce (mkIf c { .. })`.
          rounds =
            t: v:
            builtins.isAttrs v
            && builtins.elem (v._type or null) (
              [
                "if"
                "override"
              ]
              ++ prelude.optional (!(holdsModules t)) "merge"
            );
          # below an option, by the types that merge their parts as definitions
          inside =
            at: live: t: v:
            let
              name = t.name or null;
              part = k: at // { parts = at.parts.${k} or null; };
            in
            if at.sure && single v && free true t v then
              if t._protoLeafMerge or false then v else handOn live v
            else if
              name == "nullOr" && mergesItself at.kept t && (plain v || isCode v || isFile v || v ? _type)
            then
              inside (part "elemType") live t.nestedTypes.elemType v
            # nixpkgs' submodule, which the reader builds itself, takes a module: that one sees what it has, and its options
            # with their definitions
            else if
              name == "submodule"
              && !at.kept
              && !(t ? mergeDefs)
              && mergesItself at.kept t
              && (plain v || isCode v || isFile v || rounds t v)
            then
              { options, ... }:
              let
                set = names true (t.nestedTypes.freeformType or null) {
                  kept = true;
                  sure = at.sure && declarations.fixed t;
                  parts = null;
                } options (options._module.${declarations.key}.default or options);
              in
              {
                imports = [
                  declarations.module
                ]
                ++ (
                  if plain v && !(holdsModules t) then
                    [ ]
                  else if rounds t v then
                    [ { config = config set v; } ]
                  else
                    deeper [ v ] [ (module set v) ]
                );
                config = if plain v && !(holdsModules t) then set v else { };
              }
            # under an order, for a set that looks at each of its values before it gives one of them. An empty text that
            # nothing joins is the option's value.
            else if !(plain v || v == [ ] || v ? _type) then
              {
                _type = "order";
                priority = last;
                content = if v == "" && alone live then v else throw why;
              }
            else if !(plain v) || !(mergesItself at.kept t) then
              value true null null v
            else if name == "submodule" then
              let
                parts = if at.parts == null then declarations.partsOf at.sure t else at.parts;
              in
              (if holdsModules t then module else (set: set)) (names true (t.nestedTypes.freeformType or null) {
                kept = true;
                inherit (parts) sure;
                parts = parts.freeformType or null;
              } null parts.options) v
            else if name == "attrsOf" || name == "lazyAttrsOf" then
              builtins.mapAttrs (
                _:
                value true null {
                  _type = "option";
                  type = t.nestedTypes.elemType;
                  at = part "elemType";
                }
              ) v
            # an attribute set the one side refuses is merged by the other
            else if t ? nestedTypes.left && t ? nestedTypes.right then
              if !(t.nestedTypes.left.check v) then
                inside (part "right" // { kept = true; }) live t.nestedTypes.right v
              else if !(t.nestedTypes.right.check v) then
                inside (part "left" // { kept = true; }) live t.nestedTypes.left v
              else
                value true null null v
            else
              value true null null v;
          # A module's own level, a set of options and never an option. `set` gives the definitions of one, by their names.
          config =
            set: v:
            let
              ty = if builtins.isAttrs v then v._type or null else null;
            in
            if ty == "override" then
              config set (under v v.content)
            else if ty == "if" || ty == "order" then
              v // { content = config set v.content; }
            else if ty == "merge" then
              v // { contents = map (config set) v.contents; }
            else if plain v then
              set v
            else
              throw why;
          formalsOf =
            m: m.__functionArgs or (builtins.functionArgs (if m ? __functor then m.__functor m else m));
          # What the file `p` holds, as the module systems load it: under the file's name, which messages show, and with it as
          # its key, by which a file listed twice counts once and `disabledModules` finds it. What is no module is left to
          # the reader, whose message it is.
          loaded =
            set: p: m:
            let
              named = {
                _file = toString p;
                key = toString p;
              };
            in
            if isCode m then
              {
                __functionArgs = formalsOf m;
                __functor = _: args: loaded set p (m args);
              }
            else if !(builtins.isAttrs m) then
              p
            else if m ? _type then
              named // { config = config set m; }
            else
              module set (named // m);
          # A module that both sides import counts once, by its key, and the module system keeps the copy it reaches first,
          # level by level. If that is the function's, a list in it is refused though the other side gives it too. So what
          # the function imports stands eight levels deeper: the other side's copy counts if it is reached through fewer
          # files than that. How deep it stands can't be asked before all modules are loaded.
          deeper =
            from: ms:
            if builtins.any (m: !(plain m) || m ? key) from then
              [ (builtins.foldl' (m: _: { imports = [ m ]; }) { imports = ms; } (builtins.genList (i: i) 7)) ]
            else
              ms;
          module =
            set: m:
            if isCode m then
              {
                __functionArgs = formalsOf m;
                __functor = _: args: module set (m args);
              }
            else if isFile m then
              loaded set m (import m)
            else if !(builtins.isAttrs m) then
              throw why
            else if m._type or null == "if" || m._type or null == "override" then
              { config = config set m; }
            else if m ? _type then
              config set m
            else
              builtins.mapAttrs (
                k: v:
                # nixpkgs reads `require` as `imports`, before it knows an option
                if k == "imports" || k == "require" && builtins.isList v then
                  deeper v (map (module set) v)
                # what a module says of itself, and the options it declares
                else if
                  builtins.elem k [
                    "_file"
                    "_class"
                    "key"
                    "options"
                    "disabledModules"
                    "freeformType"
                  ]
                then
                  v
                else if k == "config" then
                  config set v
                else
                  (set { ${k} = v; }).${k}
              ) m;
        in
        module (names false null own opts declared);
      # Every slot of class `a` whose function cannot be delivered at this item, with what stands there instead.
      stuckIn =
        nodeName: a: item:
        let
          why = stuckFunctionRefusal (if item.id == null then anchorOf item else item.id) (hostOf item) a;
        in
        builtins.listToAttrs (
          builtins.concatLists (
            prelude.imap0 (
              i: site:
              let
                h = stuckAt item i;
              in
              if
                site.kind == "sealed"
                && h != null
                && h.class == a
              then
                [
                  {
                    name = h.slot;
                    value = standIns why nodeName item (builtins.elemAt (contentOf item).includes i) a;
                  }
                ]
              else
                [ ]
            ) (itemSites item)
          )
        );
      overrides =
        m:
        let
          ty = if builtins.isAttrs m then m._type or null else null;
        in
        ty == "override"
        || ty == "merge" && builtins.any overrides m.contents
        || (ty == "if" || ty == "order") && overrides m.content;
      # A class value with those slots filled so. A slot under a condition that fails, or outranked, is not there.
      withStandIns =
        stuck: m:
        let
          go = withStandIns stuck;
          ty = m._type or null;
        in
        if stuck == { } || !(builtins.isAttrs m) then
          m
        else if builtins.isString (m.key or null) then
          if stuck ? ${m.key} then { imports = stuck.${m.key}; } else m
        else if ty == "if" then
          if m.condition then go m.content else { }
        # A class value under a merge that holds an override is refused by the module system that reads it. As a module the
        # override would be taken, and drop the rest of the aspect without a message.
        else if ty == "merge" && builtins.any overrides m.contents then
          m
        else if ty == "merge" then
          { imports = map go m.contents; }
        else if ty == "override" || ty == "order" then
          m // { content = go m.content; }
        else if builtins.isList (m.imports or null) then
          m // { imports = map go m.imports; }
        else
          m;
      # The instances of a part written inside an applied body, at this node. With none, its site delivers
      # nothing where its condition was decided false, and refuses otherwise.
      innerOf = iid: site: "${iid}" + builtins.concatStringsSep "" (map (i: "/includes/${toString i}") site.pos);
      innerIds =
        nodeName: iid: site:
        let
          at = if iid == null then null else nestedOf nodeName iid;
        in
        if builtins.isAttrs at then listed { x = at.${innerOf iid site} or [ ]; } else [ ];
      innerDeclined =
        nodeName: iid: site:
        if iid == null then
          saysNothing nodeName site.value
        else
          builtins.elem (innerOf iid site) (declinedIn nodeName iid);
      # A function an edited copy brought into a plain list is no declaration, so no instance of it is made and it is refused by name. Not where
      # it says nothing, to the node or to an entity below it: its condition is asked, as the instance relation would ask it.
      saysNothing =
        nodeName: v:
        v ? condition
        && instances ? supplies
        && instances.supplies ? ${nodeName}
        && builtins.all (t: t.fire { } v == null) instances.supplies.${nodeName};
      # The two site kinds that deliver nothing and refuse, read by `succ` and by the shared reach
      # facts below, so both readers refuse one site by one message.
      siteRefusal =
        item: i: site:
        let
          named = if item.id == null then anchorOf item else item.id;
          hostAt = at (baseOf item ++ item.pos ++ [ i ]);
        in
        if site.kind == "foreign" then
          throw (foreignIncludeRefusal named (hostOf item) hostAt site.ref)
        else
          throw (sealedIncludeRefusal named (hostOf item) hostAt);
      # A declaration's content positions, enumerated by structural recursion over its own sub-values
      # in site order and through its anonymous declarations, so each record carries the host and
      # position the item reaching it carries. It crosses no `local` site and reads no edge (an
      # instance base reads its vertex's `entry`).
      contentTree =
        item:
        builtins.concatLists (
          prelude.imap0 (
            i: site:
            if site.kind == "content" then
              let
                c = contentItem item i site;
              in
              [ c ] ++ contentTree c
            else
              [ ]
          ) (itemSites item)
        );
      # Lazy per id and shared by every receiver: a named node's tree is built at most once per call.
      staticTree = builtins.mapAttrs (id: _: contentTree (nodeItem id)) facts.nodeData;
      # An anonymous declaration: a node its parent declares at a content site. Its records come from
      # its host's tree, never from a tree of its own, which would name it as its own host. Lazy per
      # id and shared by every receiver, as `staticTree` is.
      # A named value's node: the class of its sightings, declared by no one node.
      k2OfId =
        v:
        let
          m = builtins.match ".*@/includes/([^/]+).*" v;
        in
        if m != null then builtins.head m else null;
      # A named value's node, or content below one.
      inClass = builtins.mapAttrs (v: _: k2OfId v != null) facts.nodeData;
      isClass = builtins.mapAttrs (v: c: c && (facts.parentOf.${v} or null) == null) inClass;
      isAnon = builtins.mapAttrs (
        v: _:
        let
          p = facts.parentOf.${v} or null;
        in
        # Only an id written below an `includes` can be one, so a nested aspect never opens its parent's list:
        # a host that asks for it alone is not stopped by what its parent holds.
        p != null
        && builtins.match ".*/includes/.*" v != null
        && builtins.any (s: s.kind == "content" && (s.target or null) == v) facts.includeSitesOf.${p}
      ) facts.nodeData;
      # ── STRATUM M: THE ONE GRAPH, LIFTED, AND THE RECEIVER-ROOTED MEMBERSHIP QUERY ──
      # One evaluated `scope` per `project` call, shared by every receiver (gen-bind's crossing
      # adapter set lifts the same way), queried through the one calculus, gen-scope's `resolve`
      # (ADR-0006, ADR-0010 §1). Its answer set is the node's projection, and the vertex set of the
      # node's order scope (stratum O, below).
      # Vertices: each receiver (keyed `toJSON [ <node> ]`, a key space no hash identity enters),
      # each facts node (anonymous declarations included), each instance OCCURRENCE (keyed
      # `toJSON [ <node> <iid> ]`, one per node that reaches the instance), and each applied body's
      # anonymous content (`<iid>/includes/<i>`), shared by the occurrences of its instance. Edges, every one a fact of an earlier stratum:
      #   members  receiver → each member's facts id
      #   reaches  receiver → the occurrence of every instance the relation lists at its scope
      #   includes facts node, occurrence or applied-body content → each local target and each
      #            anonymous declaration at its sites, through inline content that is no node (static
      #            targets; at a facts node also the guard declarations reached at node scope)
      #   nested   occurrence → the occurrences, at its node, of the instances the relation lists
      #            inside it (`nestedAt.<node>.<iid>`)
      # Edges are total over malformed relation shapes: the named doors fire in O's edges.
      rid = n: builtins.toJSON [ n ];
      isVertex = v: builtins.isString v && instances.vertices ? ${v};
      localTargets =
        sites:
        builtins.concatMap (
          s:
          if s.kind == "content" && s ? target && inClass.${s.target} or false then
            [ s.target ] ++ localTargets s.sites
          else if s.kind == "local" || (s.kind == "content" && s ? target) then
            [ s.target ]
          else if s.kind == "content" then
            localTargets s.sites
          else
            [ ]
        ) sites;
      # A facts node's include edges. A named value's node has none: each node that writes a copy reaches
      # what that copy holds, through the copy's own sites (`localTargets`), so no copy speaks for another.
      edgesOf = v: if inClass.${v} then [ ] else localTargets facts.includeSitesOf.${v};
      # Every applied body's anonymous content, by its STRUCTURAL address `<iid>/includes/<i>…` (an
      # instance id's prefix, disjoint from facts ids, occurrences and receivers): its sites and its
      # node id. The lift is
      # built over addresses, which read the classifier's structure only, so listing every vertex's
      # content forces no class decision; the id is read where an answer is named (`reachedBy`), for
      # the content a receiver reaches. Content that is no node holds none below it (gen-aspects keys
      # nothing under a target-less site).
      contentSitesOf =
        addr: sites:
        builtins.concatLists (
          prelude.imap0 (
            i: s:
            let
              a = "${addr}/includes/${toString i}";
            in
            if s.kind == "content" && s ? target then
              [
                {
                  name = a;
                  value = s;
                }
              ]
              ++ contentSitesOf a s.sites
            else
              [ ]
          ) sites
        );
      instContent = builtins.listToAttrs (
        builtins.concatMap (v: contentSitesOf v (sitesOfInstance v)) (
          builtins.attrNames (removeAttrs instances.vertices (builtins.concatLists (builtins.attrValues (instances.refused or { }))))
        )
      );
      # An applied body's include edges, by address: `localTargets` with its content named by address.
      instLocal =
        addr: sites:
        builtins.concatLists (
          prelude.imap0 (
            i: s:
            if s.kind == "local" then
              [ s.target ]
            else if s.kind == "content" && s ? target then
              [ "${addr}/includes/${toString i}" ]
            else if s.kind == "content" then
              instLocal "${addr}/includes/${toString i}" s.sites
            else
              [ ]
          ) sites
        );
      staticTargets = builtins.filter (
        t: !(facts.nodeData ? ${t} && aspects.isGuardLeaf facts.nodeData.${t})
      );
      listed =
        e:
        if builtins.isAttrs e then
          builtins.concatMap (l: if builtins.isList l then builtins.filter isVertex l else [ ]) (
            builtins.attrValues e
          )
        else
          [ ];
      instTargets = v: instLocal v (sitesOfInstance v);
      # ONE shared lift: an instance vertex is lifted once per node that reaches it, as an OCCURRENCE
      # `[ node iid ]`, so the per-node nested edges are edges of one receiver-independent graph and
      # the lift is linear in the occurrences.
      occ =
        n: iid:
        builtins.toJSON [
          n
          iid
        ];
      # Every instance an edge at n names, so an edge always lands on a vertex and a relation listing
      # an instance with no `nestedAt.<n>` entry meets the named doors, never the query's.
      occs = builtins.listToAttrs (
        builtins.concatMap (
          n:
          let
            at = instances.arrives.${n} or { };
            inner = if builtins.isAttrs at then at else { };
          in
          map
            (iid: {
              name = occ n iid;
              value = {
                node = n;
                inherit iid;
              };
            })
            (
              builtins.filter isVertex (builtins.attrNames inner)
              ++ listed (instances.reaches.${n} or null)
              ++ builtins.concatMap (i: listed inner.${i}) (builtins.attrNames inner)
            )
        ) (
          # a node whose lists refuse holds none for the others to meet; its own reading refuses (`edges-reaches`)
          builtins.attrNames (removeAttrs nodes (builtins.attrNames (instances.refused or { })))
        )
      );
      lifted =
        scope.eval
          {
            parseParent = _: null;
          }
          {
            children = _: _: { };
            marks = _: _: [ ];
            edges-members =
              _: v:
              if receivers ? ${v} then
                map (memberId receivers.${v}) (nodes.${receivers.${v}}.aspects or [ ])
              else
                [ ];
            edges-reaches =
              _: v:
              if receivers ? ${v} then
                map (occ receivers.${v}) (listed (instances.reaches.${receivers.${v}} or null))
              else
                [ ];
            edges-includes =
              _: v:
              if facts.nodeData ? ${v} then
                (if aspects.isGuardLeaf facts.nodeData.${v} then [ ] else edgesOf v)
              else if occs ? ${v} then
                staticTargets (instTargets occs.${v}.iid)
              else if instContent ? ${v} then
                staticTargets (instLocal v instContent.${v}.sites)
              else
                [ ];
            edges-nested =
              _: v:
              if occs ? ${v} then
                map (occ occs.${v}.node) (listed (nestedOf occs.${v}.node occs.${v}.iid))
              else
                [ ];
          }
          (
            scope.mkRoots {
              parentGraph = scope.graph.nodes (
                builtins.attrNames receivers
                ++ builtins.attrNames facts.nodeData
                ++ builtins.attrNames occs
                ++ builtins.attrNames instContent
              );
            }
          );
      receivers = builtins.listToAttrs (
        map (n: {
          name = rid n;
          value = n;
        }) (builtins.attrNames nodes)
      );
      wf = scope.wellFormed {
        alphabet = [
          "members"
          "reaches"
          "includes"
          "nested"
        ];
        expression = "(members | reaches) (includes | nested)*";
      };
      # The query's answers, read as a SET: nothing orders over them (O orders), so any permutation
      # of M's answers gives byte-identical output.
      # Per receiver, computed once: the projection and the content items it names read one answer set.
      reachedByOf = builtins.mapAttrs (n: _: reachedBy n) nodes;
      reachedBy =
        nodeName:
        let
          answers =
            (scope.resolve {
              inherit wf;
              dataFilter = _: true;
            } lifted (rid nodeName)).answers;
          # The §2 keys this receiver holds: an applied content answer's (`k2`, read without its id)
          # and a static named class's (its id's §2 segment). An applied named answer alone at its key
          # is named by its address (a lazy id); one beside another sighting at its key, by its class id.
          k2Of =
            a:
            if instContent ? ${a.node} then (instContent.${a.node}.info or { }).k2 or null else staticK2 a.node;
          staticK2 = v: if facts.nodeData ? ${v} then k2OfId v else null;
          counts = builtins.foldl' (
            acc: a:
            let
              k = k2Of a;
            in
            if k == null then acc else acc // { ${k} = (acc.${k} or 0) + 1; }
          ) { } answers;
          # Unnamed content is lazy exactly when the nearest named content above it is: its id is keyed
          # under that class (F10), so it needs the class id only where the class does.
          lazy = a: instContent ? ${a.node} && lazyAt a.node;
          lazyAt =
            addr:
            let
              site = instContent.${addr};
              up = builtins.match "(.*)/includes/[0-9]+" addr;
              k = (site.info or { }).k2 or null;
            in
            if k != null then
              counts.${k} == 1 && !((site.info or { }).joined or false)
            else
              up != null && instContent ? ${builtins.head up} && lazyAt (builtins.head up);
        in
        builtins.listToAttrs (
          map (a: {
            name = if lazy a then a.node else occs.${a.node}.iid or instContent.${a.node}.target or a.node;
            value = instContent ? ${a.node};
          }) answers
        );
      # ── STRATUM O: ONE ORDER SCOPE PER RECEIVER, OVER ITS PROJECTION ──
      # The include graph induced on S (M's answers for the node) plus the content positions that are
      # no node, keyed `toJSON item.key`. Bases are S's named non-guard nodes and instance vertices,
      # each with its content tree. A position that is a node enters only if S holds it; one that is
      # no node has no id and enters with its anchor. Every key is generated once: a named node is a
      # base and never content, an anonymous declaration and a position appear only in their one
      # host's tree, and an applied body's content only in its instance's. `listToAttrs` would keep
      # the first of two equal keys silently, so a record's host never depends on which came first.
      ik = item: builtins.toJSON item.key;
      entry = i: {
        name = ik i;
        value = i;
      };
      # A facts vertex's entries, shared by every table over it. Each item carries the authored
      # classes it delivers, forced only after its vertex's sites pass `succ`'s refusals; only the
      # shared counts read them.
      entriesAt = builtins.mapAttrs (
        v: _:
        map
          (
            i:
            entry (
              i
              // {
                classes = builtins.seq refusedAt.${v} (classesOf (contentOf i));
              }
            )
          )
          (
            # A named value's records come from the trees of the declarations holding it, as an
            # anonymous declaration's do.
            if aspects.isGuardLeaf facts.nodeData.${v} || isAnon.${v} || inClass.${v} then
              [ ]
            else
              [ (nodeItem v) ] ++ staticTree.${v}
          )
      ) facts.nodeData;
      # A receiver's table, and `alias`: where a copy is delivered as another item than its key names.
      # The receiver's own copies of one named value are compared with each other, never through
      # another node's: a copy is delivered under a key of its own unless it is the same as one
      # already delivered (one id, and for a static class gen-aspects' `sameCopy`, since a class is
      # a closure over the whole tree's sightings). What a dropped copy holds is dropped with it,
      # except the parts it includes in another instance than the kept one and that nothing else delivers:
      # a part for a user is ann's there and bob's here. The kept copy leads to those too (`partsAt`).
      tableFor =
        nodeName: S:
        let
          base = baseFor S;
        in
        if
          !(builtins.any (g: builtins.tail g != [ ]) (
            builtins.attrValues (builtins.groupBy (e: e.value.k2) (builtins.filter (e: e.value ? k2) base))
          ))
        then
          {
            dropped = noDropped;
            alias = noAlias;
            table = builtins.listToAttrs base;
          }
        else
          let
            named = builtins.concatMap (
              e:
              if e.value ? k2 then
                [
                  {
                    i = e.value;
                    place = placeOf e.value;
                  }
                ]
              else
                [ ]
            ) base;
            # A copy can only be the same as one with its id, so each is looked up among those alone, in
            # reading order. Per place: the place of the delivered copy it repeats, or null. It reads
            # earlier copies only: those of its id, and those it is written inside.
            fate = builtins.listToAttrs (
              builtins.concatMap (
                g:
                let
                  at = builtins.elemAt g;
                  find =
                    j: k:
                    if k == j then
                      null
                    else if delivered (at k) && sameItem (at k).i (at j).i then
                      (at k).place
                    else
                      find j (k + 1);
                in
                builtins.genList (j: {
                  name = (at j).place;
                  value = find j 0;
                }) (builtins.length g)
              ) (builtins.attrValues byId)
            );
            gone = i: builtins.any (p: fate.${p} != null) (i.within or [ ]);
            delivered = c: !(gone c.i) && fate.${c.place} == null;
            # Where one id is delivered in several copies, how many of its earlier ones: the later copies'
            # `elementIds` entries say so (`eidOf`), and what is written in one carries its count.
            copyAt = builtins.listToAttrs (
              builtins.concatMap (
                g:
                let
                  ds = builtins.filter delivered g;
                in
                if builtins.tail g == [ ] || ds == [ ] then
                  [ ]
                else
                  builtins.tail (
                    prelude.imap0 (n: c: {
                      name = c.place;
                      value = n;
                    }) ds
                  )
              ) (builtins.attrValues byId)
            );
            byId = builtins.groupBy (c: c.i.id) named;
            # the holders of the copies a delivered one stands for
            alsoAt = builtins.mapAttrs (_: map (c: hostOf c.i)) (
              builtins.groupBy (c: fate.${c.place}) (builtins.filter (c: fate.${c.place} != null) named)
            );
            # The delivered copies of each name and position, counted in reading order.
            kept = builtins.concatLists (
              builtins.attrValues (
                builtins.mapAttrs (
                  k2:
                  prelude.imap0 (
                    n: c:
                    c
                    // {
                      i =
                        c.i
                        // {
                          key = [
                            "@"
                            k2
                            n
                          ];
                        }
                        // (if copyAt ? ${c.place} then { copy = copyAt.${c.place}; } else { })
                        // (if alsoAt ? ${c.place} then { also = alsoAt.${c.place}; } else { });
                    }
                  )
                ) (builtins.groupBy (c: c.i.k2) (builtins.filter delivered named))
              )
            );
            keyAt = builtins.listToAttrs (
              map (c: {
                name = c.place;
                value = ik c.i;
              }) kept
            );
            alias =
              keyAt
              // builtins.listToAttrs (
                builtins.concatMap (
                  c:
                  if fate.${c.place} == null || gone c.i then
                    [ ]
                  else
                    [
                      {
                        name = c.place;
                        value = keyAt.${fate.${c.place}};
                      }
                    ]
                ) named
              );
            keptAt = builtins.listToAttrs (
              map (c: {
                name = c.place;
                value = c.i;
              }) kept
            );
            again = c: c.i.inst != keptAt.${fate.${c.place}}.inst;
            # What a kept copy includes for the instance it sits in: the target, and the key of the item it
            # hangs on. Equal copies name the same targets at the same positions.
            partsIn =
              item:
              builtins.concatLists (
                prelude.imap0 (
                  i: site:
                  if site.kind == "content" then
                    partsIn (contentItem item i site)
                  else if
                    site.kind == "local"
                    && aspects.isGuardLeaf facts.nodeData.${site.target}
                    && !((facts.placedGuards or { }) ? ${site.target})
                  then
                    [
                      {
                        inherit (site) target;
                        on = keyOf alias item;
                      }
                    ]
                  else
                    [ ]
                ) (itemSites item)
              );
            listedAt =
              inst: id:
              (if inst == null then instances.reaches.${nodeName} or { } else nestedOf nodeName inst).${id}
                or [ ];
            # Where a repeat holds another list of parts than the item the kept copy delivers. Decided once per
            # kept copy: with no repeat in another instance, or no such include, there is nothing to compare. An
            # empty list may be a refusal, so it is never taken as equal.
            differing = builtins.concatMap (
              c:
              let
                same = byId.${c.i.id};
                parts = partsIn c.i;
                insts = map (r: r.i.inst) (
                  builtins.filter (r: fate.${r.place} == c.place && !(gone r.i) && r.i.inst != c.i.inst) same
                );
              in
              if builtins.tail same == [ ] || insts == [ ] || parts == [ ] then
                [ ]
              else
                builtins.concatMap (
                  p:
                  let
                    has = listedAt own.${p.on}.inst p.target;
                  in
                  if has != [ ] && builtins.all (inst: listedAt inst p.target == has) insts then
                    [ ]
                  else
                    map (inst: p // { inherit inst; }) insts
                ) parts
            ) kept;
            members = builtins.concatMap (k: reach nodeName null (memberId nodeName k)) (
              nodes.${nodeName}.aspects or [ ]
            );
            # What the node reaches without the repeats: a part found here is not lost.
            there =
              let
                keys = map (i: {
                  key = keyOf alias i;
                });
              in
              builtins.listToAttrs (
                map
                  (x: {
                    name = x.key;
                    value = null;
                  })
                  (
                    builtins.genericClosure {
                      startSet = keys members;
                      operator = x: if own ? ${x.key} then keys (succ nodeName own.${x.key}) else [ ];
                    }
                  )
              );
            # The instances in the order the node reaches them, every copy by its own way, breadth first. It
            # walks addresses and sites alone and makes no item.
            reached =
              let
                atInstance = iid: {
                  key = iid;
                  inst = iid;
                  sites = sitesOfInstance iid;
                };
                atTarget =
                  inst: id:
                  if aspects.isGuardLeaf facts.nodeData.${id} then
                    map atInstance (listedAt inst id)
                  else
                    [
                      {
                        key = id;
                        inst = null;
                        sites = facts.includeSitesOf.${id};
                      }
                    ];
              in
              map (x: x.key) (
                builtins.genericClosure {
                  startSet = builtins.concatMap (k: atTarget null (memberId nodeName k)) (
                    nodes.${nodeName}.aspects or [ ]
                  );
                  operator =
                    x:
                    builtins.concatLists (
                      prelude.imap0 (
                        i: site:
                        if site.kind == "local" then
                          atTarget x.inst site.target
                        else if site.kind == "nested" then
                          map atInstance (innerIds nodeName x.inst site)
                        else if site.kind == "content" then
                          [
                            {
                              key = "${x.key}/includes/${toString i}";
                              inherit (x) inst;
                              inherit (site) sites;
                            }
                          ]
                        else
                          [ ]
                      ) x.sites
                    );
                }
              );
            lost = builtins.concatMap (
              d:
              map (part: d // { inherit part; }) (
                builtins.filter (part: !(there ? ${ik part})) (instancesAt nodeName d.inst d.target)
              )
            ) differing;
            # Per item and target: the kept copy's parts and the lost ones, read off in the order their
            # instances are reached, never by an instance id.
            partsAt =
              let
                byItem = ps: builtins.mapAttrs (_: builtins.groupBy (p: p.target)) (builtins.groupBy (p: p.on) ps);
                holders = byItem lost;
                keptParts = builtins.concatMap (
                  on:
                  let
                    inherit (own.${on}) inst;
                  in
                  builtins.concatMap (
                    target:
                    map (part: {
                      inherit
                        on
                        target
                        inst
                        part
                        ;
                    }) (instancesAt nodeName inst target)
                  ) (builtins.attrNames holders.${on})
                ) (builtins.attrNames holders);
                byInst = builtins.groupBy (p: toString p.inst) (keptParts ++ lost);
                inOrder = builtins.concatMap (k: byInst.${k} or [ ]) ([ "" ] ++ reached);
              in
              builtins.mapAttrs (
                _:
                builtins.mapAttrs (
                  _: ps:
                  map (x: x.part) (
                    builtins.genericClosure {
                      startSet = map (p: {
                        key = p.part.id;
                        inherit (p) part;
                      }) ps;
                      operator = _: [ ];
                    }
                  )
                )
              ) (byItem inOrder);
            own = builtins.listToAttrs (
              builtins.filter (e: !(e.value ? k2 || e.value ? under)) base
              ++ builtins.concatMap (c: map entry ([ c.i ] ++ unnamedBelow c.i)) kept
            );
          in
          {
            dropped = map (c: if again c then c.i // { repeats = true; } else c.i) (
              builtins.filter (c: fate.${c.place} != null && !(gone c.i)) named
            );
            inherit alias;
            repeats = map (c: {
              copy = c.i;
              kept = keptAt.${fate.${c.place}};
            }) (builtins.filter (c: fate.${c.place} != null && !(gone c.i)) named);
            table =
              if lost == [ ] then
                own
              else
                own // builtins.mapAttrs (k: parts: own.${k} // { inherit parts; }) partsAt;
          };
      # A table no copy repeats in: the empty fields, shared so a reach pays nothing for them.
      noAlias = { };
      noDropped = [ ];
      # An item's `elementIds` entry: its id, or, for a later differing copy of an id this node already
      # receives, `{ id; copy; }`. It is no string, so using it as a key is an error, never a lost copy.
      # Both fields are forced, so that error names them.
      eidOf =
        item:
        let
          id = item.cid or item.id;
          inherit (item) copy;
        in
        if item ? copy then builtins.seq id (builtins.seq copy { inherit id copy; }) else id;
      placeOf =
        item:
        let
          w = writtenAt item;
        in
        builtins.toJSON [
          w.anchor
          w.pos
        ];
      # Two items of one receiver's table are the same copy: one id, and where a static class holds
      # them, gen-aspects' `sameCopy` over their sightings.
      sameItem =
        a: b: a.id == b.id && (!(a ? sighting) || aspects.sameCopy (sightingOf a) (sightingOf b));
      sightingOf =
        item:
        let
          w = writtenAt item;
        in
        {
          elem = contentOf item;
          applied = item.inst != null;
          digest = item.digest or facts.includeDigestsOf.${w.host}.${builtins.toJSON (w.base ++ w.pos)};
        };
      # A kept copy's unnamed content, as `contentTree` walks it, stopping at the next named value.
      unnamedBelow =
        item:
        builtins.concatLists (
          prelude.imap0 (
            i: site:
            if site.kind != "content" then
              [ ]
            else
              let
                c = contentItem item i site;
              in
              if c ? k2 then [ ] else [ (c // { classes = classesOf (contentOf c); }) ] ++ unnamedBelow c
          ) (itemSites item)
        );
      # The item keys a relation (`relationOf`) reaches from its start keys.
      reachedIn =
        rel:
        builtins.listToAttrs (
          map
            (x: {
              name = x.key;
              value = null;
            })
            (
              builtins.genericClosure {
                startSet = map (key: { inherit key; }) rel.startKeys;
                operator = x: map (key: { inherit key; }) rel.succOf.${x.key};
              }
            )
        );
      # What a receiver's dropped copies hold, by id: M reaches it, and the copy each repeats delivers
      # its equal. Two equal copies can hold it under two ids (a guard, a value at another position). The
      # content written in a repeat of another instance's copy is held so too, but not its parts: they are
      # due, since the kept copy leads to them.
      heldBy =
        nodeName: dropped:
        let
          holds =
            i:
            if i ? repeats then
              map (x: x // { repeats = true; }) (
                builtins.filter (x: x.inst == null || x.pos != [ ]) (succ nodeName i)
              )
            else
              succ nodeName i;
          at = map (i: {
            key = placeOf i;
            inherit i;
          });
        in
        builtins.listToAttrs (
          map
            (x: {
              name = toString x.i.id;
              value = null;
            })
            (
              builtins.genericClosure {
                startSet = at (builtins.concatMap holds dropped);
                operator = x: at (holds x.i);
              }
            )
        );
      # The parity door's first arm, over the vertices of S absent from O's answers. One that only a
      # dropped copy holds is excused, since the copy it repeats delivers its equal. What a member or a
      # delivered element holds is due, whatever a dropped copy also holds.
      undelivered =
        nodeName: inst: dropped: inQuery: elements: missing:
        let
          held = heldBy nodeName dropped;
          due = dueOf nodeName inst inQuery elements;
          extra = builtins.filter (v: !(held ? ${v}) || due ? ${v}) missing;
        in
        if extra != [ ] then throw (projectionParityRefusal nodeName (builtins.head extra) true) else null;
      # The ids a node's members and its delivered elements hold, as a set. It reads the classified sites
      # at the place each element's value is read (`contentOf`), never `succ`, `itemSites` or O's table:
      # it judges those, so a fault in one must not hide here too.
      # A copy is dropped with what it holds, since its equal delivers the same. Under a selection two equal
      # copies can hold parts for different entities, so each part of the dropped one needs its like, the
      # same position and arguments, in the kept one. Where it has none the receiver refuses.
      lossless =
        nodeName: tabled:
        let
          argsOf = i: if i.inst == null then i.id else builtins.toJSON instances.vertices.${i.inst}.formals;
          lost =
            c: k:
            builtins.concatLists (
              prelude.imap0 (
                i: site:
                let
                  at = item: builtins.elemAt (itemSites item) i;
                  held =
                    item:
                    if (at item).kind == "local" then
                      item.parts.${(at item).target} or (reach nodeName item.inst (at item).target)
                    else
                      map instItem (innerIds nodeName item.inst (at item));
                  has = map argsOf (held k);
                in
                if site.kind == "content" then
                  lost (contentItem c i site) (contentItem k i (at k))
                else if site.kind == "local" || site.kind == "nested" then
                  builtins.filter (x: !(builtins.elem (argsOf x) has)) (held c)
                else
                  [ ]
              ) (itemSites c)
            );
          bad = builtins.filter (r: lost r.copy (tabled.table.${ik r.kept} or r.kept) != [ ]) (tabled.repeats or [ ]);
          r = builtins.head bad;
        in
        if bad == [ ] then
          null
        else
          throw "gen-delivery: project: node '${nodeName}' reaches the named value '${toString r.copy.k2}' in two places, and the copies hold parts for different entities, so delivering one copy would lose a part. Give the two values different names, or take the entity in the part that holds the value.";
      dueOf =
        nodeName: inst: inQuery: elements:
        let
          reachIds =
            iid: id:
            if aspects.isGuardLeaf facts.nodeData.${id} then
              listed {
                at =
                  (if iid == null then instances.reaches.${nodeName} or null else nestedOf nodeName iid).${id} or [ ];
              }
            else
              [ id ];
          holds =
            iid: addr: sites:
            builtins.concatLists (
              prelude.imap0 (
                i: s:
                let
                  a = "${addr}/includes/${toString i}";
                in
                if s.kind == "local" then
                  reachIds iid s.target
                else if s.kind == "nested" then
                  innerIds nodeName iid s
                else if s.kind != "content" then
                  [ ]
                else if s ? target then
                  # An applied body's content is in S by its address where its id is lazy (`reachedBy`).
                  [ (if iid != null && inQuery ? ${a} then a else s.target) ]
                else
                  holds iid a s.sites
              ) sites
            );
          heldAt =
            item:
            let
              w = writtenAt item;
            in
            holds item.inst (builtins.foldl' (a: i: "${a}/includes/${toString i}") w.anchor w.pos) (
              builtins.foldl' (sites: i: (builtins.elemAt sites i).sites) (
                if item.inst != null then sitesOfInstance item.inst else facts.includeSitesOf.${w.anchor}
              ) w.pos
            );
        in
        builtins.listToAttrs (
          map
            (name: {
              inherit name;
              value = null;
            })
            (
              builtins.concatMap (k: reachIds null (memberId nodeName k)) (inst.aspects or [ ])
              ++ builtins.concatMap heldAt elements
            )
        );
      # The key an item is delivered under, in a table with these aliases.
      keyOf =
        alias: item: if alias == { } || !(item ? k2) then ik item else alias.${placeOf item} or (ik item);
      baseFor =
        S:
        let
          names = builtins.attrNames S;
          # The instances S holds, by declaration, include positions compared as numbers: as text `10`
          # sorts before `9`, so an unrelated include written earlier would change which copy is read
          # first. An applied body's content is no instance and is never sorted; each key is built once.
          instancesOf = builtins.sort before (
            builtins.concatMap (
              v:
              if !(facts.nodeData ? ${v}) && isVertex v then
                [
                  {
                    inherit v;
                    at = builtins.toJSON [
                      (instances.instantiates.${v} or [ ])
                      v
                    ];
                  }
                ]
              else
                [ ]
            ) names
          );
          before =
            a: b:
            let
              c = builtins.compareVersions a.at b.at;
            in
            if c == 0 then a.at < b.at else c < 0;
        in
        # A value written both in a static declaration and in an applied body is read at the first.
        staticBase S names
        ++ builtins.filter (e: e.value.id == null || S ? ${e.value.id}) (
          builtins.concatMap (
            x: map entry ([ (instItem x.v) ] ++ contentTree (instItem x.v // { inherit S; }))
          ) instancesOf
        );
      # The entries of the facts vertices S holds, in name order.
      staticBase =
        S: names:
        builtins.filter (e: e.value.id == null || S ? ${e.value.id}) (
          builtins.concatMap (v: if facts.nodeData ? ${v} then entriesAt.${v} else [ ]) names
        );
      rootK = builtins.toJSON [ ];
      # The calculus takes letters in alphabet order at each vertex, so the root's member reaches
      # take one letter and every other vertex's site-ordered successors the other.
      orderWf = scope.wellFormed {
        alphabet = [
          "members"
          "includes"
        ];
        expression = "members includes*";
      };
      # The node's element list: O's first-reach answers from the root, mapped to their records.
      # Its edges are the member reaches, in declared order, and `succ`, whose doors fire from these
      # edge reads. An edge leaving S refuses by the parity door's second arm; the start keys are
      # forced before the answers are read, so on the per-node strata an emptied S refuses even where
      # an injected `scope` never runs O's edges. On the shared path O runs only on an element read:
      # where a class's shared count is positive the length door refuses there, and where it is 0 the
      # class key is absent and nothing reads O, so an S emptied by an injected `scope` drops silently.
      ordered =
        nodeName: inst:
        { table, alias, ... }:
        let
          keyIn =
            item:
            let
              k = keyOf alias item;
            in
            if table ? ${k} then
              k
            else
              throw (projectionParityRefusal nodeName (if item.id != null then item.id else k) false);
          startKeys = map keyIn (
            builtins.concatMap (k: reach nodeName null (memberId nodeName k)) (inst.aspects or [ ])
          );
          g =
            scope.eval
              {
                parseParent = _: null;
              }
              {
                children = _: _: { };
                marks = _: _: [ ];
                edges-members = _: v: if v == rootK then startKeys else [ ];
                edges-includes = _: v: if v == rootK then [ ] else map keyIn (succ nodeName table.${v});
              }
              (
                scope.mkRoots {
                  parentGraph = scope.graph.nodes ([ rootK ] ++ builtins.attrNames table);
                }
              );
        in
        builtins.deepSeq startKeys (
          map (a: table.${a.node}) (
            (scope.resolve {
              wf = orderWf;
              dataFilter = _: true;
            } g rootK).answers
          )
        );
      # THE RELATION the requested order and the published record read: the node's O table, its start
      # keys and its successors, each `succ`'s admitted edge checked by `keyIn`, memoised per key
      # (`succOf`) so the order and the record share one evaluation. `ordered` reads the same `succ`
      # and the same door per vertex, without the memo, so the declared order pays nothing for it.
      relationOf =
        nodeName: inst:
        {
          table,
          alias,
          dropped,
          ...
        }:
        let
          keyIn =
            item:
            let
              k = keyOf alias item;
            in
            if table ? ${k} then
              k
            else
              throw (projectionParityRefusal nodeName (if item.id != null then item.id else k) false);
        in
        {
          inherit table dropped keyIn;
          startKeys = map keyIn (
            builtins.concatMap (k: reach nodeName null (memberId nodeName k)) (inst.aspects or [ ])
          );
          succOf = builtins.mapAttrs (_: item: map keyIn (succ nodeName item)) table;
        };
      # ── WHAT THE ITEM TABLE CANNOT SHOW: THE REACHES NOTHING DECIDED ──
      # The order refuses such a reach by name (`succ`); the table only lacks it, and a reader of it would
      # take "not decided" for "not there". `undecidedAt` holds where the relation lists no instance and did
      # not decline: the undecided door, the no-instance door, and a placed guard whose binding is open,
      # which the relation never walked. A malformed edge list reads as undecided.
      undecidedAt =
        nodeName: inst: id:
        let
          edges = if inst == null then instances.reaches.${nodeName} or null else nestedOf nodeName inst;
          declined =
            if inst == null then
              instances.declined.reaches.${nodeName} or [ ]
            else
              declinedIn nodeName inst;
        in
        aspects.isGuardLeaf facts.nodeData.${id}
        && listed { at = edges.${id} or null; } == [ ]
        && !(edges != null && builtins.isList declined && builtins.elem id declined);
      # A node's undecided reaches over the published items: at its members (`roots`), and at each item
      # that holds one, the aspects it may lead to and the keys it does lead to. An item has a row too where
      # it holds a site the order refuses because no aspect of this tree can be named there (`blind`), and
      # the row says so (`opaque`). Either site is handed to `succ` as one that leads nowhere, so every
      # other keeps its position and its doors.
      undecidedOf =
        nodeName: rel: table:
        let
          openAt = item: s: s.kind == "local" && undecidedAt nodeName item.inst s.target;
          blind =
            item: s:
            if s.kind == "nested" then
              innerIds nodeName item.inst s == [ ] && !(innerDeclined nodeName item.inst s)
            else
              s.kind != "local" && s.kind != "content";
          held = item: s: blind item s || openAt item s;
          nowhere = {
            kind = "local";
            target = "";
          };
          members = map (memberId nodeName) (nodes.${nodeName}.aspects or [ ]);
          isOpen = undecidedAt nodeName null;
          roots = {
            aspects = builtins.filter isOpen members;
            successors = map rel.keyIn (
              builtins.concatMap (id: if isOpen id then [ ] else reach nodeName null id) members
            );
          };
          items = builtins.mapAttrs (_: item: {
            aspects = map (s: s.target) (builtins.filter (openAt item) (itemSites item));
            opaque = builtins.any (blind item) (itemSites item);
            successors = map rel.keyIn (
              succ nodeName (
                item
                // {
                  parts = (item.parts or { }) // {
                    "" = [ ];
                  };
                  sites = map (s: if held item s then nowhere else s) (itemSites item);
                }
              )
            );
          }) (prelude.filterAttrs (_: item: builtins.any (held item) (itemSites item)) table);
        in
        {
          inherit roots items;
          behind = builtins.listToAttrs (
            map
              (x: {
                name = x.key;
                value = behindOf.${x.key};
              })
              (
                builtins.genericClosure {
                  startSet = map (key: { inherit key; }) (
                    roots.aspects ++ builtins.concatMap (i: i.aspects) (builtins.attrValues items)
                  );
                  operator = x: map (key: { inherit key; }) behindOf.${x.key}.aspects;
                }
              )
          );
        };
      # What a declaration includes, a guard's as if it fired: inline content opened (`localTargets`), and
      # whether an include in it is one that only a run, or another tree, could name.
      behindOf = builtins.mapAttrs (
        id: _:
        let
          sites = facts.includeSitesOf.${id};
          opaqueIn = builtins.any (s: if s.kind == "content" then opaqueIn s.sites else s.kind != "local");
        in
        {
          aspects =
            if inClass.${id} && !(aspects.isGuardLeaf facts.nodeData.${id}) then [ ] else localTargets sites;
          opaque = opaqueIn sites;
        }
      ) facts.nodeData;
      # The requested order (`order = "preorder"`): first-occurrence depth-first order over the same
      # relation, one visited set across the roots, visit before descent (gen-graph `expandPreorder`).
      preordered =
        rel:
        builtins.deepSeq rel.startKeys (
          map (k: rel.table.${k})
            (graph.expandPreorder { } {
              roots = rel.startKeys;
              key = k: k;
              edges = k: rel.succOf.${k};
            }).nodes
        );
      # ── HOW DEEP AN ELEMENT LIES ──
      # The module system reads deep imports first. An element given by value lies deeper than one listed by name (the
      # site's `lower`, gen-aspects `siteAt`), and with it what stands unnamed or by value inside it; what it lists by
      # name does not. The depth belongs to the way a node first reaches the element, never to the item, which nodes
      # share. So it is found along the finished order, and only at a node that holds such a site at all.
      # An aspect that is only another one (`ed = config.aspects.other;`) lies deeper itself, listed by name.
      lowersAt = builtins.mapAttrs (
        id: sites: lowerSelf id > 0 || builtins.any (site: site ? lower) sites
      ) facts.includeSitesOf;
      # a placed guard's is its site's
      lowerSelf =
        id: if (facts.placedGuards or { }) ? ${id} then 0 else facts.nodeData.${id}.meta.importsLower or 0;
      holdsLower =
        item:
        if item.pos == [ ] && item.inst == null && !(item ? sites) then
          lowersAt.${item.id}
        else
          builtins.any (site: site ? lower) (itemSites item) || lowerItem item > 0;
      lowerItem = item: if item.pos == [ ] && !(item ? sites) then lowerSelf (declOf item) else 0;
      # The elements that lie deeper, by key. The site that led to an element is the first one of the element that led
      # to it: in a breadth-first order the earliest element that has it, in a depth-first one the last before it.
      lowersOf =
        nodeName: elements:
        let
          rel = relsOf.${nodeName};
          keys = map ik elements;
          placeAt = builtins.listToAttrs (prelude.imap0 (value: name: { inherit name value; }) keys);
          steps = prelude.imap0 (
            n: from:
            let
              item = rel.table.${from};
            in
            builtins.concatLists (
              prelude.imap0 (
                i: tos:
                let
                  site = builtins.elemAt (itemSites item) i;
                in
                builtins.concatMap (
                  to:
                  let
                    name = rel.keyIn to;
                  in
                  if placeAt.${name} or (-1) > n then
                    [
                      {
                        inherit name;
                        value = {
                          inherit from;
                          byName = site.kind == "local" && !(site ? lower) && !(isPlaced site);
                          # a class function in a copied list has the place its slot or that list gives it, at any copy
                          own =
                            if isPlaced site && isFunctionItem to then
                              0
                            # gen-aspects laid one step of it inside the value (`meta.laidInside`)
                            else
                              site.lower or 0 - (if (site.value.meta or { }).laidInside or false then 1 else 0);
                        };
                      }
                    ]
                  else
                    [ ]
                ) tos
              ) (succBySite null nodeName item)
            )
          ) keys;
          led = builtins.listToAttrs (
            builtins.concatLists (if order == "preorder" then prelude.reverseList steps else steps)
          );
          # a member is there before anything it could be found in, breadth first
          via = if order == "preorder" then led else removeAttrs led rel.startKeys;
          isPlaced = site: site.kind == "local" && (facts.placedGuards or { }) ? ${site.target};
          isFunctionItem =
            to:
            to.inst != null
            && (
              let
                entry = contentOf to;
              in
              builtins.any (a: isLifted (liftIn entry.${a})) (classesOf entry)
            );
          lowers =
            builtins.listToAttrs (
              map (name: {
                inherit name;
                value = lowerItem rel.table.${name};
              }) rel.startKeys
            )
            // builtins.mapAttrs (
              k: led: if led.byName then lowerItem rel.table.${k} else lowers.${led.from} or 0 + led.own
            ) via;
        in
        # in their order, so none waits for a chain of others
        builtins.foldl' (acc: k: builtins.seq (lowers.${k} or 0) acc) lowers keys;
      # a class value `n` imports deeper than it was written (gen-merge `deferredModule` folds one so)
      laidDeeper = n: v: if n == 0 then v else laidDeeper (n - 1) { imports = [ { imports = [ v ]; } ]; };
      # The entry an item delivers: a node's value or an instance's entry, or the element at the
      # site's position inside its anchor's `includes`, descending through each level's `includes`.
      contentOf =
        item:
        let
          w = writtenAt item;
          e = builtins.foldl' (e: i: builtins.elemAt e.includes i) (
            if item.inst != null then instances.vertices.${item.inst}.entry else facts.nodeData.${w.anchor}
          ) w.pos;
        in
        # an edited copy passed no type; it alone is a finished value at a position that is no node
        if item.free or false && e ? id_hash && (e.__guard or false) != true then
          e // builtins.mapAttrs (_: settledIn) (builtins.intersectAttrs classKeySet e)
        else
          e;
      classKeySet = prelude.filterAttrs (_: k: (k.category or null) == "class") (cnf.keySemantics or { });
      # a class value with the priority and the condition at its root settled: they rank inside the element, never against another aspect
      settledIn =
        v:
        let
          ty = if builtins.isAttrs v then v._type or null else null;
        in
        if ty == "override" then
          settledIn v.content
        else if ty == "if" && builtins.isBool v.condition then
          if v.condition then settledIn v.content else null
        else
          v;
      # ── THE KEY SET IS DECIDED FROM SHARED FACTS; THE ORDER STAYS PER NODE ──
      # A node's `classes` key set and each list's length are its element SET's, never its ORDER's.
      # M distributes over the first step: `members (includes | nested)*` from a receiver is the
      # union, over its members, of `includes*` from each member (a facts vertex has no `nested`
      # edge), so a static reach is one resolution PER FACTS VERTEX, shared by every receiver, and a
      # node's projection is the union of its members' reaches. A reach's facts (its set, O's table
      # over it and the table's counts) are shared per facts vertex by every node whose one member it
      # is. The counts read each delivered item's classes only after its vertex's sites pass `succ`'s
      # own refusals, so a reach that O would refuse refuses here first. A node whose reach meets a
      # guard leaf, or that the instance relation lists, takes the per-node strata whole: its
      # instances live at its own scope.
      # The static stratum's own graph: the facts vertices and their `includes` edges, the shared
      # lift without its receivers and occurrences, so a static reach reads neither and its vertex
      # set does not grow with the node set.
      staticWf = scope.wellFormed {
        alphabet = [ "includes" ];
        expression = "includes*";
      };
      staticLifted =
        scope.eval
          {
            parseParent = _: null;
          }
          {
            children = _: _: { };
            marks = _: _: [ ];
            edges-includes =
              _: v:
              if facts.nodeData ? ${v} && !(aspects.isGuardLeaf facts.nodeData.${v}) then edgesOf v else [ ];
          }
          (
            scope.mkRoots {
              parentGraph = scope.graph.nodes (builtins.attrNames facts.nodeData);
            }
          );
      reachOf = builtins.mapAttrs (
        v: _:
        map (a: a.node) (
          (scope.resolve {
            wf = staticWf;
            dataFilter = _: true;
          } staticLifted v).answers
        )
      ) facts.nodeData;
      # Per facts vertex: its items' sites pass `succ`'s refusals, every site kind `succ` does not
      # deliver refusing by `succ`'s own arm. An anonymous declaration's sites are its host's items.
      refusedAt = builtins.mapAttrs (
        v: _:
        builtins.foldl' (
          acc: item:
          let
            sites = itemSites item;
          in
          builtins.foldl' (
            acc': i:
            let
              site = builtins.elemAt sites i;
            in
            if site.kind != "local" && site.kind != "content" then siteRefusal item i site else acc'
          ) acc (builtins.genList (i: i) (builtins.length sites))
        ) null ([ (nodeItem v) ] ++ staticTree.${v})
      ) facts.nodeData;
      setOf =
        vs:
        builtins.listToAttrs (
          map (v: {
            name = v;
            value = false;
          }) vs
        );
      # A static reach's facts: its set, O's table over it (the one table both O and the counts read),
      # and the table's count per authored class. Null when S meets a guard leaf: its instances live
      # at the reaching node's own scope.
      staticFacts =
        S:
        let
          names = builtins.attrNames S;
        in
        if builtins.any (v: aspects.isGuardLeaf facts.nodeData.${v}) names then
          null
        else if builtins.any (v: inClass.${v}) names then
          let
            # No node is named: S holds no guard leaf here, so no copy sits in an instance and none is read.
            inherit (tableFor null S) table alias dropped;
          in
          {
            inherit
              S
              table
              alias
              dropped
              ;
            counts = countsOf table;
          }
        else
          # THE PLAIN REACH. S holds the node of every named copy it reaches, so a set with none has
          # nothing to compare, order or drop, and pays for none of it.
          let
            table = builtins.listToAttrs (staticBase S names);
          in
          {
            inherit S table;
            alias = noAlias;
            dropped = noDropped;
            counts = countsOf table;
          };
      countsOf =
        table:
        builtins.mapAttrs (_: builtins.length) (
          builtins.groupBy (a: a) (builtins.concatMap (i: i.classes) (builtins.attrValues table))
        );
      # One member's reach, shared by every node whose member list is that one vertex.
      staticAt = builtins.mapAttrs (v: _: staticFacts (setOf reachOf.${v})) facts.nodeData;
      sharedReach =
        nodeName: inst:
        if instances.reaches ? ${nodeName} || instances.arrives ? ${nodeName} then
          null
        else
          let
            ids = map (memberId nodeName) (inst.aspects or [ ]);
          in
          if builtins.length ids == 1 then
            staticAt.${builtins.head ids}
          else
            staticFacts (setOf (builtins.concatMap (v: reachOf.${v}) ids));
      # O's half of a node: its element list over M's projection and the positional projections of it
      # (classes; element and occurrence ids). It reads the node's static facts in place
      # (`sharedOf.<node>`, null on the per-node strata): a select bound as an argument would cost each
      # node a thunk on the fleet read (tests-process `fleet-per-host`).
      orderOf =
        nodeName: inst:
        let
          # M's projection, then O's element list over it (declared order: shortlex over declared
          # positions).
          # The node's static facts, or null on the per-node strata (`sharedOf`, read in place).
          inQuery = if sharedOf.${nodeName} == null then reachedByOf.${nodeName} else sharedOf.${nodeName}.S;
          elements =
            if order == "preorder" then preordered relsOf.${nodeName} else ordered nodeName inst tabled;
          tabled = if sharedOf.${nodeName} == null then tableFor nodeName inQuery else sharedOf.${nodeName};
          inOrder = builtins.listToAttrs (
            map (i: {
              name = i.id;
              value = null;
            }) (builtins.filter (i: i.id != null) elements)
          );
          delivers =
            v:
            (instances.vertices ? ${v})
            || inQuery.${v}
            || (facts.nodeData ? ${v} && !(aspects.isGuardLeaf facts.nodeData.${v}));
          # THE PROJECTION-PARITY DOOR, folded into O. Its second arm fires at O's edges (`keyIn`); its
          # first here, where a delivered vertex of S is absent from O's answers. Guards and inline
          # positions that are no node are not delivered vertices, so neither side counts them; an
          # anonymous declaration is one, so both do.
          _parity =
            let
              missing = builtins.filter (v: delivers v && !(inOrder ? ${v})) (builtins.attrNames inQuery);
            in
            if missing != [ ] then
              builtins.seq (lossless nodeName tabled) undelivered nodeName inst tabled.dropped inQuery elements missing
            else
              null;
          reached = builtins.seq _parity (
            map (
              item:
              let
                entry = contentOf item;
              in
              {
                inherit entry item;
                classes = classesOf entry;
                eid = eidOf item;
                # The contributing instance: inline content belongs to its host's occurrence.
                oid = item.host or item.id;
                also = item.also or [ ];
              }
            ) elements
          );
          deeper =
            if builtins.any holdsLower elements then
              { by = lowersOf nodeName elements; }
            else
              null;
          authored = dedup (builtins.concatMap (r: r.classes) reached);
          # Per delivery class: its one authored class and the reached elements carrying it, in
          # closure order. `classes` and `elementIds` are two positional projections of this list.
          delivered = builtins.mapAttrs (
            _: as:
            let
              a = builtins.head as;
            in
            {
              inherit a;
              elements = builtins.filter (r: builtins.elem a r.classes) reached;
            }
          ) groups;
          groups = builtins.groupBy (a: (deliveryClasses.${nodeName} or { }).${a} or a) authored;
          _collisionCheck = builtins.foldl' (
            acc: dc:
            if builtins.length groups.${dc} > 1 then
              throw (deliveryCollisionRefusal nodeName dc groups.${dc})
            else
              acc
          ) null (builtins.attrNames groups);
        in
        {
          classes = builtins.seq _collisionCheck (
            builtins.mapAttrs (
              _: d:
              withoutOutranked (instances.outranked.${nodeName} or { }) d ((
                if deeper == null then
                  vs: vs
                else
                  prelude.imap0 (i: laidDeeper (deeper.by.${ik (builtins.elemAt d.elements i).item} or 0))
              )
                (
                  # A node that reaches no instance has nothing to place, unless inline content brings a function applied
                  # before. Asking opens nothing new: whether an element has content of the class already opened its value.
                  if
                    (instances.reaches.${nodeName} or { }) != { }
                    || (instances.arrives.${nodeName} or { }) != { }
                    || builtins.any (
                      r: r.item.inst == null && r.item ? host && r.item.id != null && brings.${r.item.id}.${d.a} or false
                    ) d.elements
                  then
                    placed nodeName inOrder elements d.a d.elements
                  else
                    map (r: r.entry.${d.a}) d.elements
                ))
            ) delivered
          );
          # The two identity projections share one attribute, so a read of neither (`realize`'s)
          # allocates no thunk for the second.
          ids = builtins.seq _collisionCheck {
            elementIds = builtins.mapAttrs (_: d: map (r: r.eid) d.elements) delivered;
            occurrenceIds = builtins.mapAttrs (_: d: map (r: r.oid) d.elements) delivered;
            recordIds = builtins.mapAttrs (
              _: d:
              map (
                r:
                if r.also == [ ] then
                  recordsOf nodeName r.oid
                else
                  let
                    all = builtins.concatMap (recordsOf nodeName) ([ r.oid ] ++ r.also);
                    keyed = builtins.groupBy toString all;
                  in
                  map (k: builtins.head keyed.${k}) (builtins.attrNames keyed)
              ) d.elements
            ) delivered;
          };
        };
      # Another definition of the same aspect, in an instance of its own, outranks this class value here (gen-aspects
      # `outranked`): the element is an empty module. Decided inside `imports`, as below.
      withoutOutranked =
        outranked: d: vs:
        if outranked == { } then
          vs
        else
          prelude.imap0 (
            i: v:
            let
              inherit (builtins.elemAt d.elements i) item;
              gone = item.pos == [ ] && outranked.${d.a} or { } ? ${item.inst};
            in
            if item.inst == null then
              v
            else if isFold v then
              v // { imports = if gone then [ ] else v.imports; }
            else if gone then
              { imports = [ ]; }
            else
              v
          ) vs;
      # A class function is lowered to an instance of its own, a child of the aspect it was written in, and
      # its definition leaves a slot in that aspect's class fold (gen-rules `walk`): an empty module whose
      # `key` names the function. Its value is delivered in the slot, so it stands among the definitions
      # where it was written; the instance's own element is then an empty module, and `classes` stays
      # positional beside `elementIds`. Both are decided inside `imports`, so an element's WHNF forces no
      # authored value. A node that reaches no instance has nothing to place.
      # A sibling definition's `mkForce` drops the slot in the class fold, as it drops a plain definition, and the
      # function's value goes with it (den-hoag-hc8q7, case A).
      authored = x: if x ? imports && x.imports != [ ] then builtins.head x.imports else null;
      isLifted = m: builtins.isAttrs m && m ? __lift;
      # THE HOLDER of a class function that stands in a list: the unnamed part, or else the aspect, its position names.
      # It says where to look for the slot and proves nothing: a position leaves out the registry it was made in, and
      # another evaluation counts its modules as this one does. So it is a NAME, taken from ids alone, and no node is
      # read for it: a node of this tree that shares the name may be one that throws, at no host that asks. A reader
      # looks at a holder only where it is delivered. null: the id names none. One table for every node.
      isPart = id: builtins.elem "includes" (facts.nodeData.${id}.meta.loc or [ ]);
      holders = builtins.mapAttrs (
        id: parent:
        let
          above = builtins.match "(.*)/includes/[^/]*" id;
        in
        if parent != null && (builtins.match ".*/includes/.*" parent != null || !(isPart id)) then
          parent
        else if above != null && isPart id then
          builtins.head above
        else
          null
      ) facts.parentOf;
      # the declaration an element stands for: its instance's, or its own
      declOf =
        item:
        if item.inst == null then
          (if item.id == null then "" else item.id)
        else
          builtins.head (instances.instantiates.${item.inst} or [ "" ]);
      # `slotTable.<node>.<class>.<key>`: every slot in a static aspect's class value, its own and those that came with a
      # value taken from another aspect (`inherit (other) nixos includes`). Shared by every node.
      slotTable = builtins.mapAttrs (
        _: v:
        if builtins.isAttrs v && !(aspects.isGuardLeaf v) then
          builtins.mapAttrs (_: c: builtins.groupBy (k: k) (slotsOf c)) v
        else
          { }
      ) facts.nodeData;
      keysBelow =
        m:
        if builtins.isAttrs m && builtins.isList (m.imports or null) then
          builtins.concatMap (
            n: if builtins.isAttrs n && builtins.isString (n.key or null) then [ n.key ] else keysBelow n
          ) m.imports
        else
          [ ];
      # The functions written at class keys, by the slot each left. Read for a slot that nothing at a node fills, and never
      # else: it asks every aspect whether it is one, and one that throws is none.
      functionFor = builtins.listToAttrs (
        builtins.concatMap (
          id:
          let
            v = facts.nodeData.${id};
            is = builtins.tryEval (aspects.isGuardLeaf v && v ? meta.holds);
          in
          if is.success && is.value then
            [
              {
                name = v.meta.holds.slot;
                value = {
                  inherit id v;
                };
              }
            ]
          else
            [ ]
        ) (builtins.attrNames facts.nodeData)
      );
      # every `key` in a class value as it is delivered, under any property; no condition is asked
      keysIn =
        m:
        if !(builtins.isAttrs m) then
          [ ]
        else if builtins.isString (m.key or null) then
          [ m.key ]
        else if m ? _type then
          (if m._type == "merge" then builtins.concatMap keysIn m.contents else keysIn (m.content or null))
        else if builtins.isList (m.imports or null) then
          builtins.concatMap keysIn m.imports
        else
          [ ];
      # A SLOT NOTHING FILLS. The class value came without its function: the list went elsewhere, was dropped, or was never
      # copied. The function is known by the slot, so what it would have said here is refused by name, as for one that
      # cannot be delivered (`standIns`); where it would have said nothing the slot stays the empty module it is.
      # A function delivered at this node, in whichever element, is not missing.
      withLeft =
        nodeName: a: brought: row: m:
        # what a static aspect's class value holds is known once for every node (`slotTable`); most hold no slot
        if row.r.item.inst == null && row.r.item.pos == [ ] && slotTable.${row.r.item.id}.${a} or { } == { } then
          m
        else if !(builtins.isAttrs m && builtins.isList (m.imports or null)) then
          m
        else
          m
          // {
            imports =
              let
                left = builtins.filter (k: !(brought ? ${k}) && functionFor ? ${k}) (keysIn m);
              in
              if left == [ ] then
                m.imports
              else
                (withStandIns (prelude.genAttrs left (
                  k:
                  let
                    inherit (functionFor.${k}) id v;
                    inherit (row.r) item;
                    why =
                      leftFunctionRefusal (if item.id == null then anchorOf item else item.id) (hostOf item)
                        v.meta.holds.class
                        (if holders.${id} or null == null then id else holders.${id});
                  in
                  standIns why nodeName item v v.meta.holds.class
                )) m).imports;
          };
      # every slot in a class value, this aspect's own and those it copied
      # `filledIn` walks the same way, so a slot listed here is one it fills
      slotsOf =
        v:
        if isFold v then
          builtins.concatMap (x: if slotOf x != null then [ (slotOf x) ] else keysBelow x) v.imports
        # named content of an applied body is published as authored, so its slot is the value itself
        else if builtins.isAttrs v && v ? key then
          [ v.key ]
        else
          [ ];
      # a class value as the class fold makes it, the one shape whose slots are filled inside
      isFold = v: builtins.isAttrs v && builtins.attrNames v == [ "imports" ];
      slotOf =
        x:
        let
          m = authored x;
        in
        if builtins.isAttrs m && m ? key then m.key else null;
      # ONE ANSWER, READ BY BOTH SIDES. For every class function a node delivers, `to` names the elements of this node
      # whose slot it fills (`fillersOf`, which names only one that is here and holds the slot). A holder fills its slots
      # with the functions whose `to` names it, and a function's own element is emptied where its `to` is not empty. The
      # only other way to be empty is `isDropped`: the place that wrote the function is here and has lost the slot. Where
      # another element here still holds that slot, and nothing fills it, the function stands there (`open`).
      # A COPY (`includes = other.includes`, `other // ..`) is delivered unless its slot is filled here. Nothing asks
      # the aspect it was copied from: neither a name nor a position proves which aspect that was.
      placed =
        nodeName: inOrder: items: a: elements:
        let
          at = {
            inherit
              nodeName
              inOrder
              items
              a
              elements
              ;
            # Per holder and slot, the copies of that function here. Once per host and class, and only where a slot stands twice:
            # searched per copy it grew with the square of the copied aspects.
            copiesAt = builtins.mapAttrs (
              _: hs:
              builtins.mapAttrs (_: fs: prelude.unique (map (h: declOf h.item) fs)) (
                builtins.groupBy (h: (liftIn h.entry.${a}).__lift) hs
              )
            ) (
              builtins.groupBy (h: holders.${declOf h.item}) (
                builtins.filter (
                  h:
                  h.item.inst != null
                  && h.item.pos == [ ]
                  && holders.${declOf h.item} or null != null
                  && isLifted (liftIn h.entry.${a})
                ) elements
              )
            );
            bodies = builtins.listToAttrs (
              map (r: {
                name = spotOf r.item;
                value = r;
              }) (builtins.filter (r: r.item.inst != null || r.item ? src) elements)
            );
          };
          rows = map (
            r:
            let
              # an inline element without an instance can hold one too: a value that was fired and then written as a
              # definition brings its functions applied
              lift =
                if
                  r.item.inst == null && !(r.item ? host && r.item.id != null && brings.${r.item.id}.${a} or false)
                then
                  null
                else
                  liftIn r.entry.${a};
            in
            if isLifted lift then
              rec {
                inherit r lift;
                to = fillersOf at r lift;
                dropped = to == [ ] && isDropped at r.item lift;
              }
            else
              { inherit r; }
          ) elements;
          # by holder, then by slot
          fillsOf =
            spotsOf:
            builtins.mapAttrs (_: builtins.groupBy (f: f.lift.__lift)) (
              builtins.groupBy (f: f.spot) (
                builtins.concatMap (
                  row:
                  map (spot: {
                    inherit spot row;
                    inherit (row) lift;
                  }) (spotsOf row)
                ) rows
              )
            );
          filled = fillsOf (row: row.to or [ ]);
          # the functions delivered here, by their slots
          brought = builtins.groupBy (row: row.lift.__lift) (builtins.filter (row: row ? lift) rows);
          # Where a dropped function still stands: the other elements here that hold its slot, where no function fills
          # it. The class value was copied there without the function.
          dropped = builtins.groupBy (row: row.lift.__lift) (
            builtins.filter (row: row.dropped or false) rows
          );
          open = builtins.mapAttrs (
            slot: _:
            builtins.filter (spot: !(filled.${spot} or { } ? ${slot})) (
              map (h: spotOf h.item) (builtins.filter (h: builtins.elem slot (slotsOf h.entry.${a})) elements)
            )
          ) dropped;
          standsAt = row: if row.dropped or false then open.${row.lift.__lift} else row.to or [ ];
          fills = if dropped == { } then filled else fillsOf standsAt;
        in
        map (
          row:
          withLeft nodeName a brought row (
            if builtins.any isOutranked (row.r.entry.includes or [ ]) then
              withStandIns (stuckIn nodeName a row.r.item) (placedAt at fills row)
            else
              placedAt at fills row
          )
        ) rows;
      # Static content written inside a list. It can hold a class function without an instance: a value that was fired and
      # then given as a definition brings its functions applied.
      # `brings.<node>.<class>`: whether it does, for every such node once
      brings = builtins.mapAttrs (
        _: v:
        if builtins.isAttrs v && builtins.elem "includes" (v.meta.loc or [ ]) then
          builtins.mapAttrs (_: c: isLifted (liftIn c)) v
        else
          { }
      ) facts.nodeData;
      # the class function an element delivers, or null
      liftIn =
        v:
        if builtins.isAttrs v && builtins.isList (v.imports or null) && v.imports != [ ] then
          authored (builtins.head v.imports)
        else
          null;
      # where an item stands at a node: a static aspect's id, or the instance and the path in its body
      spotOf =
        item:
        if item.inst == null && item.pos == [ ] then
          item.id
        else
          (if item.inst == null then anchorOf item else item.inst)
          + builtins.concatStringsSep "" (map (i: "/includes/${toString i}") item.pos);
      fillersOf =
        at: r: lift:
        let
          inherit (at) a;
          inherit (r) item;
          id = declOf item;
          holder = holders.${id} or null;
          # the value delivered here counts: a named part's is the one its receiver wrote, not its node's
          held =
            spot:
            if at.bodies ? ${spot} then
              builtins.groupBy (k: k) (slotsOf at.bodies.${spot}.entry.${a})
            else if at.inOrder ? ${spot} then
              slotTable.${spot}.${a} or { }
            else
              { };
          namedBy = spot: if builtins.length ((held spot).${lift.__lift} or [ ]) == 1 then [ spot ] else [ ];
          # A function copied more than once into one aspect: as many slots as copies, and each copy takes one (`filledEach`)
          eachIts =
            spot:
            let
              slots = (held spot).${lift.__lift} or [ ];
            in
            if
              slots != [ ] && builtins.length slots == builtins.length (at.copiesAt.${spot}.${lift.__lift} or [ ])
            then
              [ spot ]
            else
              [ ];
          # no static position names the holder: the elements here whose `includes` hold it
          searched = map (h: spotOf h.item) (
            builtins.filter (
              h:
              builtins.elem lift.__lift (slotsOf h.entry.${a})
              && builtins.any (s: s.key == item.key) (succAmong (instanced h.item) at.nodeName h.item)
            ) at.elements
          );
        in
        if item.pos != [ ] then
          (if item.inst == null then [ ] else namedBy (spotOf (item // { pos = prelude.init item.pos; })))
        else if holder != null && at.inOrder ? ${holder} then
          (if namedBy holder == [ ] then eachIts holder else [ holder ])
        # a holder that is not delivered here by its name: a guard's applied body, or nothing of this node
        else if
          item.inst == null
          || (
            if holder == null then
              facts.nodeData ? ${id} && isPart id
            else
              !(builtins.any (h: h.item.inst != null && declOf h.item == holder) at.elements)
          )
        then
          [ ]
        else
          searched;
      # Whether the place that wrote a function has lost its slot, as a sibling's `mkForce` drops a plain definition. A
      # lowering that marks a value `__lift` left the slot it names, so a class without that slot was emptied. Asked of
      # the applied body around the function, or of the aspect that placed it: one that is here, that wrote it itself
      # (gen-aspects marks an element placed again `copied`), and with no other element here that lists it.
      isDropped =
        at: item: lift:
        let
          id = declOf item;
          holder = holders.${id} or null;
          lost =
            v:
            v ? ${at.a}
            && (v.${at.a} == null || isFold v.${at.a})
            && !(builtins.elem lift.__lift (slotsOf v.${at.a}));
          body = contentOf (item // { pos = prelude.init item.pos; });
        in
        if item.inst == null || item ? src then
          false
        else if item.pos != [ ] then
          builtins.isAttrs body && lost body
        # A part: its place is the element of the body around it that lists it. Whether the list came with another aspect's or its
        # slot was forced away can't be told there, so neither leaving the function out nor delivering it is safe.
        else if !(facts.nodeData ? ${id}) then
          lost (elementAt (holderOf id)) && throw (stuckFunctionRefusal id (hostOf item) at.a)
        else if facts.nodeData.${id}.meta ? copied then
          # a copy: only where the list it was copied from had outranked it, and its slot did not come along
          holder != null
          && !(aspects.isGuardLeaf facts.nodeData.${holder})
          && facts.nodeData.${id}.meta.holds.outranked or false
          && !(builtins.elem lift.__lift (slotsOf (facts.nodeData.${holder}.${at.a} or null)))
        else
          holder != null
          && at.inOrder ? ${holder}
          && !(facts.nodeData.${id}.meta ? copied)
          && lost facts.nodeData.${holder}
          && !(builtins.any (
            h: spotOf h != holder && builtins.any (s: (s.target or null) == id) (itemSites h)
          ) at.items);
      # what a part's declaration names: an instance's entry, or the element at a place in one
      holderOf = id: builtins.head (builtins.match "(.*)/includes/[^/]*" id);
      elementAt =
        id:
        if instances.vertices ? ${id} then
          instances.vertices.${id}.entry
        else
          builtins.elemAt (elementAt (holderOf id)).includes (
            builtins.fromJSON (builtins.head (builtins.match ".*/includes/([0-9]+)" id))
          );
      placedAt =
        at: fills: row:
        let
          inherit (at) a;
          inherit (row) r;
          v = r.entry.${a};
          mine = fills.${spotOf r.item} or null;
        in
        if isFold v then
          # a function no slot takes stands one import level above a plain value, where an applied value stands
          if row ? to && row.to == [ ] && r.item.inst != null && r.item.pos == [ ] && !row.dropped then
            builtins.head v.imports
          else
            (
              v
              // {
                imports =
                  if row ? to then
                    if row.to != [ ] || row.dropped then [ ] else v.imports
                  else if mine == null then
                    v.imports
                  else if builtins.any manyCopies (builtins.attrValues mine) then
                    (filledEach (bySlots v mine) { } v).value.imports
                  else
                    builtins.concatMap (filledIn mine) v.imports;
              }
            )
        else
          v;
      # one definition of a class value, its slot filled, or the slots inside a value taken from another aspect; a slot
      # whose function did not fire, or an authored module with a `key`, stays as it is
      filledIn =
        mine: x:
        let
          slot = slotOf x;
        in
        if slot == null then
          [ (filledBelow mine x) ]
        else if mine ? ${slot} then
          map (f: x // { imports = [ f.lift ]; }) mine.${slot}
        else
          [ x ];
      # the functions that fill one slot name, by the copy each is an instance of
      copiesOf = fs: builtins.attrValues (builtins.groupBy (f: declOf f.row.r.item) fs);
      manyCopies = fs: builtins.length fs > 1 && builtins.length (copiesOf fs) > 1;
      # For each slot name of `v`, what its first, second, .. slot takes. Where slots and copies are not as many, every
      # function goes into each, as into a slot that stands once: nothing is left out.
      bySlots =
        v: mine:
        let
          slots = builtins.groupBy (k: k) (slotsOf v);
        in
        builtins.mapAttrs (
          k: fs:
          let
            copies = copiesOf fs;
            n = builtins.length (slots.${k} or [ ]);
          in
          if builtins.length copies == n then copies else builtins.genList (_: fs) n
        ) mine;
      # A class value that holds one slot name more than once, a copy in each. The copies are equal, so which stands where
      # says nothing. `seen.<slot>`: how many of that name were passed.
      filledEach =
        copies: seen: m:
        if builtins.isAttrs m && builtins.isString (m.key or null) then
          let
            n = seen.${m.key} or 0;
            here = builtins.elemAt copies.${m.key} n;
          in
          if copies ? ${m.key} && n < builtins.length copies.${m.key} then
            {
              seen = seen // {
                ${m.key} = n + 1;
              };
              value =
                if builtins.length here == 1 then
                  (builtins.head here).lift
                else
                  { imports = map (f: f.lift) here; };
            }
          else
            {
              inherit seen;
              value = m;
            }
        else if builtins.isAttrs m && builtins.isList (m.imports or null) then
          let
            done =
              builtins.foldl'
                (
                  acc: n:
                  let
                    x = filledEach copies acc.seen n;
                  in
                  {
                    inherit (x) seen;
                    imports = acc.imports ++ [ x.value ];
                  }
                )
                {
                  inherit seen;
                  imports = [ ];
                }
                m.imports;
          in
          {
            inherit (done) seen;
            value = m // {
              inherit (done) imports;
            };
          }
        else
          {
            inherit seen;
            value = m;
          };
      # a class value taken from another aspect, the slots in it filled where they stand
      filledBelow =
        bySlot: m:
        if !(builtins.isAttrs m && builtins.isList (m.imports or null)) then
          m
        else
          m
          // {
            imports = map (
              n:
              if builtins.isAttrs n && builtins.isString (n.key or null) then
                if !(bySlot ? ${n.key}) then
                  n
                else if builtins.length bySlot.${n.key} == 1 then
                  (builtins.head bySlot.${n.key}).lift
                else
                  { imports = map (l: l.lift) bySlot.${n.key}; }
              else
                filledBelow bySlot n
            ) m.imports;
          };
      instanced =
        item: site:
        if site.kind == "content" then
          item.inst != null
        else
          site.kind != "local"
          || !(facts.nodeData ? ${site.target})
          || aspects.isGuardLeaf facts.nodeData.${site.target};
      # A node's classes on the shared path: each list's length from the shared count, its elements
      # from O, so a list's WHNF (and so the realization predicate, `!= [ ]`) reads no order. The two
      # agree by the length door, read on an element.
      sized =
        nodeName: dc: n:
        let
          xs = ordersOf.${nodeName}.classes.${dc};
          checked = if builtins.length xs == n then xs else throw (projectionParityRefusal nodeName dc false);
        in
        builtins.genList (i: builtins.elemAt checked i) n;
      sharedClassesOf =
        nodeName: counted:
        # With no entry each authored class is its own delivery class, so no two collide.
        if !(deliveryClasses ? ${nodeName}) then
          builtins.mapAttrs (sized nodeName) counted
        else
          let
            entryMap = deliveryClasses.${nodeName};
            groups = builtins.groupBy (a: entryMap.${a} or a) (builtins.attrNames counted);
            _collisionCheck = builtins.foldl' (
              acc: dc:
              if builtins.length groups.${dc} > 1 then
                throw (deliveryCollisionRefusal nodeName dc groups.${dc})
              else
                acc
            ) null (builtins.attrNames groups);
          in
          builtins.seq _collisionCheck (
            builtins.mapAttrs (dc: as: sized nodeName dc counted.${builtins.head as}) groups
          );
      # Per node, shared by its entry and by `occurrenceIds`.
      sharedOf = builtins.mapAttrs sharedReach nodes;
      ordersOf = builtins.mapAttrs orderOf nodes;
      # Per node, the one relation its order and its `occurrenceGraph` read, over its O table.
      relsOf = builtins.mapAttrs (
        nodeName: inst:
        relationOf nodeName inst (
          if sharedOf.${nodeName} == null then
            tableFor nodeName reachedByOf.${nodeName}
          else
            sharedOf.${nodeName}
        )
      ) nodes;
    in
    {
      nodes = builtins.mapAttrs (nodeName: inst: {
        bindings = {
          node = inst;
        };
        classes =
          if sharedOf.${nodeName} == null then
            ordersOf.${nodeName}.classes
          else
            sharedClassesOf nodeName sharedOf.${nodeName}.counts;
        elementIds = ordersOf.${nodeName}.ids.elementIds;
      }) nodes;
      # `{ <node> = { <delivery class> = [ <instance id> ]; }; }`: each element's CONTRIBUTING
      # INSTANCE, positional beside `elementIds`. Inline content belongs to its host,
      # so an anonymous declaration's or an applied body's `<iid>/includes/<i>` is never one. Held at
      # the projection's top level, so a node entry allocates nothing for it.
      occurrenceIds = builtins.mapAttrs (nodeName: _: ordersOf.${nodeName}.ids.occurrenceIds) nodes;
      # THE RECORDS each delivered element belongs to, positional beside `elementIds`: the way from content
      # to edges. An element id names content; its records name where it stands, and carry the edges.
      recordIds = builtins.mapAttrs (nodeName: _: ordersOf.${nodeName}.ids.recordIds) nodes;
      # `{ <node> = { roots = [ itemKey ]; items.<itemKey> = { successors; eid; oid; entry; }; undecided; }; }`:
      # the node's delivery relation, the graph both orders walk. Its domain is the node's O table:
      # every reachable item, contentless and target-less positions and applied-body content
      # included, the synthetic order root excluded. Roots are the member reaches in authored order,
      # each in the relation's instance order; successors are `succ`'s, in authored include
      # position, repetitions kept. An item key is opaque: a traversal key, never an id. Lazy per
      # node, item and field: reading roots or successors forces no entry. `undecided` names what the items
      # cannot show (`undecidedOf`), beside them and never in them; no read of the others forces it.
      occurrenceGraph = builtins.mapAttrs (
        nodeName: _:
        let
          rel = relsOf.${nodeName};
          # An instance only a dropped copy holds is no item of the relation.
          held = if rel.dropped == [ ] then { } else heldBy nodeName rel.dropped;
          table =
            if builtins.any isVertex (builtins.attrNames held) then
              builtins.intersectAttrs (reachedIn rel) rel.table
            else
              rel.table;
        in
        {
          roots = rel.startKeys;
          items = builtins.mapAttrs (k: item: {
            successors = rel.succOf.${k};
            # `orderOf`'s `reached` attribution, item for item.
            eid = eidOf item;
            oid = item.host or item.id;
            entry = contentOf item;
          }) table;
          undecided = undecidedOf nodeName rel table;
        }
      ) nodes;
    };

  # `project` — the flat aspect registry plus the per-node build projection. Both keys were
  # published by the dissolving library's compose result; they are this surface's own now.
  #
  # `project { selectNodes ?; deliveryClasses ?; instances ?; } cnf values`.
  # The options are one closed set first, a `prelude.door` refused by name and catchably at
  # `project opts`'s own WHNF. `selectNodes` is an option because a caller may omit it — its absence
  # is refused only where the node set is read, so an `aspects`-only caller never supplies it (the
  # criterion at `selector` below). `cnf` is NOT: its absence is refused at the root on every input,
  # so it is a required operand, the configuration the predicate reads, positional and before the
  # values, the subject the surface projects. `project { selectNodes = …; } cnf` is a projection
  # awaiting its values.
  project =
    prelude.door
      {
        name = "gen-delivery.project";
        optional = [
          "selectNodes"
          "deliveryClasses"
          "instances"
          "order"
        ];
      }
      (
        o: cnf: values:
        projectCore o cnf values
      );

  projectCore =
    o: cnf: values:
    let
      # `values` — the resolved config VALUES of the caller's own evaluation.
      #
      # `cnf` — THE DECLARATION INPUT, the caller's own `mkAspectSchema` argument, arriving BESIDE
      # the values rather than through them. `null` is not a default: it is the absent state, and
      # `requireCnf` refuses it by name. Absence here is a decision, and a defaulted category
      # source would silently degrade the predicate to the shape test being removed.
      #
      # `values → { <node> = instance; }` — names which resolved attrset holds the node instances.
      # `null` is the ABSENT state, not a default. A default here (`v: v.<name> or { }`) bakes a
      # DOMAIN word into this surface and converts a missing registry into a well-typed empty one,
      # which is the vanishing ADR-0035 removes: any registry not spelled `<name>` projected `{ }`
      # with no diagnostic.
      selectNodes = o.selectNodes or null;
      # Forced by the `seq` below rather than only where the predicate reads it. A registry with no
      # member aspects never reaches the predicate at all, so a lazy refusal would let the surface
      # be CONSTRUCTED with no category source and stay silent until some later fixture happened to
      # have content — which is a refusal that fires on the size of the input.
      declaration = requireCnf cnf;
      # Forced where `nodes` is read, NOT under the `seq` below, and that is the criterion the
      # `declaration` comment above states rather than an omission: a refusal must not fire on the
      # SIZE of the input. `cnf` is read only by the predicate, so an empty registry would never
      # reach it — hence the eager force there. `selector`'s absence is independent of every input;
      # it throws iff the formal was omitted, on any `values` whatever, so the criterion is already
      # satisfied at `nodes` and forcing it a level up would only couple an `aspects`-only caller to
      # a node selector it never reads.
      selector =
        if selectNodes != null then
          selectNodes
        else
          throw "gen-delivery: project: no node selector — `selectNodes` is required and has no default. It names WHICH resolved attrset of the caller's values holds the node instances.";
      # `selectNodes` is caller-supplied; a non-attrset result would die inside `mapAttrs` as an
      # anonymous "expected a set" — name the surface, the arg, and the contract instead. Checked
      # HERE, once, so every reader of the node set (the projection and the map's node check below)
      # meets this refusal first and none of them blames its own input for the selector's fault.
      nodes =
        let
          selected = selector values;
        in
        if builtins.isAttrs selected then
          selected
        else
          throw "gen-delivery: project: selectNodes must return an attrset of node instances ({ <node> = <instance>; }), got ${builtins.typeOf selected}";
      # `{ <node> = { <authored class> = <delivery class>; }; }` — the delivery-class map. An absent
      # field is `{ }` and an absent entry the identity, so a caller passing no map projects exactly
      # as before. It is DATA derived from the caller's values, never from this projection's output.
      deliveryClasses = o.deliveryClasses or { };
      # THE MAP'S DOORS, forced at the root beside `declaration` because they read only the map, the
      # declaration and the node set. The node set is read only when the map is non-empty, so an
      # empty map reads neither `values` nor `selectNodes` and nothing here fires on the size of the
      # input. An entry for a class the node has no content for is ACCEPTED: the caller cannot know
      # where content is without reading the projection, which the domain restriction forbids.
      _deliveryClassesCheck =
        if !(builtins.isAttrs deliveryClasses) then
          throw "gen-delivery: project: deliveryClasses must be an attrset { <node> = { <authored class> = <delivery class>; }; }, got ${builtins.typeOf deliveryClasses}"
        else
          builtins.foldl' (
            acc: n:
            let
              e = deliveryClasses.${n};
            in
            if !(builtins.isAttrs e) then
              throw "gen-delivery: project: deliveryClasses.${n} must be an attrset { <authored class> = <delivery class>; }, got ${builtins.typeOf e}"
            else if !(nodes ? ${n}) then
              throw "gen-delivery: project: deliveryClasses names node '${n}', which the projection does not carry; the entry would readdress nothing"
            else
              builtins.foldl' (
                acc': a:
                if aspects.keyCategory declaration a != "class" then
                  throw "gen-delivery: project: deliveryClasses.${n}.${a} readdresses '${a}', which is not declared category \"class\" in cnf"
                else if !(builtins.isString e.${a}) then
                  throw "gen-delivery: project: deliveryClasses.${n}.${a} must be one delivery class name (a string), got ${builtins.typeOf e.${a}}; an authored class is delivered to exactly one delivery class"
                else
                  acc'
              ) acc (builtins.attrNames e)
          ) null (builtins.attrNames deliveryClasses);
      # gen-aspects' instance relation (`instancesFor`), the materialised view the include closure
      # reads a reached parametric node through. An absent field is the empty relation, so a caller
      # passing none meets the no-instance door at every parametric reach. Forced at the root, beside
      # the map: the record is the producer's whole output, so a partial one is refused rather than
      # read as empty. COST: the seven fields are forced to WHNF, and gen-aspects forces every pass on
      # any field read, so every `project` call carrying `instances` pays the whole relation, a
      # `bindings` read included. The empty relation's `containment` and `innermost` are `null`, never
      # `{ }`: an empty forest would read every subtree route as open (den-hoag-esbvg P3), and `forward`
      # refuses a subtree route over `null` by name.
      instances =
        let
          v = o.instances;
        in
        if !(o ? instances) then
          {
            vertices = { };
            instantiates = { };
            reaches = { };
            nestedAt = { };
            arrives = { };
            recordsAt = { };
            recordOf = { };
            placedAt = { };
            declined = {
              arrives = { };
              reaches = { };
              nestedAt = { };
            };
            containment = null;
            innermost = null;
          }
        else if
          builtins.isAttrs v
          &&
            # `supplies`, `refused` and `outranked` may be absent: a relation made by hand need not say them
            builtins.attrNames (removeAttrs v [ "supplies" "refused" "outranked" ]) == [
              "arrives"
              "containment"
              "declined"
              "innermost"
              "instantiates"
              "nestedAt"
              "placedAt"
              "reaches"
              "recordOf"
              "recordsAt"
              "vertices"
            ]
          && builtins.all builtins.isAttrs (builtins.attrValues v)
          &&
            builtins.attrNames (removeAttrs v.declined [ "unread" ]) == [
              "arrives"
              "nestedAt"
              "reaches"
            ]
          && builtins.all builtins.isAttrs (builtins.attrValues v.declined)
        then
          v
        else
          throw instancesShapeRefusal;
      # One facts record per `project` call, shared by the flat registry and the node projection: each
      # node's sites are a thunk in it, resolved at most once however many nodes reach that node.
      facts = aspects.projectionFacts declaration (values.aspects or { });
      # The flat registry is gen-aspects' published cnf-aware view (`facts.registry`), over the walk the
      # node set comes from, never a second walk: a declared value carrying `name` is not read as an
      # aspect, and a throwing declared value is not forced.
      registry = if values ? aspects then facts.registry else { };
      # The element order, one of two disciplines over one relation: `"shortlex"` (the default)
      # orders by declared position, `"preorder"` by first occurrence, depth first. Forced at the root:
      # it reads no input, so its refusal fires on every input.
      order =
        let
          v = o.order or "shortlex";
        in
        if v == "shortlex" || v == "preorder" then
          v
        else
          throw "gen-delivery: project: order must be \"shortlex\" or \"preorder\", got ${
            if builtins.isString v then "\"${v}\"" else builtins.typeOf v
          }";
    in
    builtins.seq declaration (
      builtins.seq _deliveryClassesCheck (
        builtins.seq order (
          builtins.seq instances {
            # The FLAT aspect registry (keyed by aspect path): each entry carries its per-class
            # deferredModule fields. The deferredModules are inspectable but unforced, so class bodies
            # cross into a target's evaluation unevaluated. Absent an `aspects` surface, this is empty.
            aspects = registry;

            # The per-node build projection — a node-keyed reshape of the flat registry, driven by each
            # node's `aspects` membership. This is what the terminal builds from. Beside it, each
            # element's contributing instance (`occurrenceIds`), the attribution `forward` reads.
            inherit (projectNodes declaration facts deliveryClasses instances order nodes values)
              nodes
              occurrenceIds
              recordIds
              occurrenceGraph
              ;
            # The entity graph, carried from the relation (one hand-off, den-hoag-esbvg §2.4): the one-step
            # `containment` and the `innermost` view, read by `forward`'s subtree routes; `null` without
            # `instances`.
            inherit (instances) containment innermost;
          }
        )
      )
    );

  # `realize` — the terminal registry fold. PURE (builtins only, no nixpkgs). It turns a `project`
  # result plus a per-class terminal into class-major artifacts:
  #
  #     realize { bindings ? {}; refinements ? {}; layerOrder ? …; extraModules ? {}; }
  #       terminals projected -> { <class>.<node> = artifact; }
  #
  # For each class that has a terminal, every node whose projection carries a NON-EMPTY module list
  # for that class is realized by calling the terminal with the pinned contract (below). A node with
  # no content for a class does not appear under it — the output is class-major and content-driven.
  # A node carrying content for a class with NO terminal refuses by name: that content is an address
  # naming no point of the realization, and would otherwise be dropped.
  # Each consumed `projected.nodes.<name>` entry MUST carry `bindings` and `classes`, so the bare
  # `nc.bindings` and `.classes` reads below fail loud on a malformed projection rather than papering
  # over it. `classes` is read for every node at the result's WHNF (the content check), so an entry
  # without it fails the whole result.
  #
  # Terminal contract (every field pinned):
  #   name         the node's registry key (string).
  #   modules      `projected.nodes.<name>.classes.<class>` — this class's deferredModule list.
  #                Opaque and unforced; the terminal decides whether/when to evaluate it.
  #   bindings     the contribution layers folded in the DECLARED order (`layerOrder`). There is no
  #                separate `node` field — `bindings.node` IS the resolved instance, contributed by
  #                the projection layer.
  #   extent       the `realized.<class>` set itself — a lazy cross-node accessor for THIS class,
  #                and for this class ONLY: a terminal never receives a peer class's set. Its SPINE
  #                is the class's node keys, so reading the keys forces no peer artifact.
  #   extraModules the extras ADDRESSED to this class at this node (`[]` when absent) — never a
  #                peer class's, by the same rule as `extent`.
  #   passthrough  the TARGET-OWNED channel, present IFF the node's projection entry carries one.
  #                Opaque: this surface never reads inside it, and the keys in it are the
  #                consumer's own (`osConfig` is one framework's instance of one).
  #
  # The layer inputs and the extras are one closed options set
  # first, a `prelude.door` refused by name and catchably at `realize opts`'s own WHNF. The terminals
  # are configuration and the projection the subject the fold realizes, so `realize opts terminals`
  # is a realization awaiting its projection.
  realize =
    prelude.door
      {
        name = "gen-delivery.realize";
        optional = [
          "bindings"
          "refinements"
          "layerOrder"
          "extraModules"
        ];
      }
      (
        o: terminals: projected:
        realizeCore o terminals projected
      );

  realizeCore =
    o: terminals: projected:
    let
      # `projected` — a `project` result; only `.nodes` (the per-node build projection) is consumed.
      # `terminals` — `{ <class> = terminal; }`: which classes to realize, and how. The output keys
      # are exactly these class names.
      # THE GLOBAL contribution layer: one attrset applied to every node. It holds bindings and
      # nothing else — a key here named after a node is a binding named after a node, not that
      # node's refinement.
      bindings = o.bindings or { };
      # THE PER-NODE contribution layer: `{ <node> = <attrset>; }`. A separate input from the
      # global layer, which is what keeps the two namespaces apart by construction.
      refinements = o.refinements or { };
      # THE DECLARED ORDER over those layers, least-specific first. A default value, readable and
      # overridable; never an implicit order, and never derived from what kind of thing a layer is.
      layerOrder = o.layerOrder or defaultLayerOrder;
      # `{ <class>.<node> = [ module ]; }` — extras ADDRESSED to one class's terminal at one node,
      # the same coordinate as the output (`[]` when absent). Every address must be a point of the
      # realization or it refuses by name (the checks below). Extras SUPPLEMENT a realization and
      # never create one: they are not declared content (ADR-0028's Rider).
      #
      # ★ DOMAIN RESTRICTION. Forcing the result forces `extraModules`' class names and each
      # per-class map to WHNF, and the spine of `projected.nodes` and each node's class SET (the
      # content check); forcing a class's set `realized.<class>` also forces the class list of each
      # node addressed under that class. An address set — or a projection — DERIVED FROM `realize`'s
      # OWN OUTPUT therefore diverges (uncatchable infinite recursion): a total check must read every
      # address before the realization it guards is observable, so no placement of the check admits
      # it. Derive addresses and projections from the values, never from the realization.
      extraModules = o.extraModules or { };

      nodes = projected.nodes;

      # THE DECLARED ORDER IS TOTAL OVER THE LAYERS, IN BOTH DIRECTIONS. An omitted layer is a
      # DELETED CONTRIBUTION, not a shorter list: drop `projection` and `bindings.node` — which this
      # contract documents as always present — silently vanishes, and the terminal that reads it
      # fails deep inside the target, far from the edit. ADR-0029's precondition is a DECLARED TOTAL
      # order, and one direction guarded is not that. A DUPLICATED layer is refused for the same
      # reason: the fold consumes the list positionally, so the LAST occurrence would decide —
      # silently inverting the declared precedence — and a sequence with duplicates is not an order.
      # Checked once per call and forced at the root, for the same reason the category source is: a
      # realization with no nodes never reaches the per-node fold, so a lazy check would fire on the
      # SIZE of the input.
      _layerOrderCheck =
        let
          sep = builtins.concatStringsSep ", ";
          missing = builtins.filter (l: !(builtins.elem l layerOrder)) defaultLayerOrder;
          unknown = builtins.filter (l: !(builtins.elem l defaultLayerOrder)) layerOrder;
          duplicated = builtins.filter (
            l: builtins.length (builtins.filter (x: x == l) layerOrder) > 1
          ) defaultLayerOrder;
        in
        if missing != [ ] then
          throw "gen-delivery: realize: layerOrder omits contribution layer(s) ${sep missing} — the order is DECLARED and TOTAL over ${sep defaultLayerOrder}, so an omitted layer deletes its contribution"
        else if unknown != [ ] then
          throw "gen-delivery: realize: layerOrder names ${sep unknown}, which is not a contribution layer (declared: ${sep defaultLayerOrder})"
        else if duplicated != [ ] then
          throw "gen-delivery: realize: layerOrder repeats contribution layer(s) ${sep duplicated} — a sequence with duplicates is not an order, and the LAST occurrence would decide, silently inverting the declared precedence"
        else
          null;

      # THE INLET IS ADDRESSED, AND EVERY ADDRESS MUST BE A POINT OF THE REALIZATION. An address that
      # names no point would drop its extras silently, so each one refuses by name instead. The
      # shape and class halves are forced at the root beside `_layerOrderCheck`, for the same reason:
      # they read only `extraModules` and `terminals`. A per-class map with no nodes (`{ d = { }; }`)
      # is no address, so it never refuses.
      _extraModulesCheck = builtins.foldl' (
        acc: className:
        let
          perNode = extraModules.${className};
        in
        if !(builtins.isAttrs perNode) then
          throw "gen-delivery: realize: extraModules.${className} is not an attrset — extraModules is CLASS-MAJOR, { <class>.<node> = [ module ]; }"
        else if perNode != { } && !(terminals ? ${className}) then
          throw "gen-delivery: realize: extraModules.${className}.${builtins.head (builtins.attrNames perNode)} addresses class ${className}, which has no terminal — the extras would be dropped"
        else
          acc
      ) null (builtins.attrNames extraModules);

      # The node half is REFUSED AT ITS OWNER'S LEVEL, on the class spine it guards: reading
      # `realized.<class>` already forces the node keys and every node's list for this class, so the
      # check forces nothing that spine did not, and the result's own spine never reads a class list
      # of a class that has a terminal. Its predicate is the fold's own: `nodes ? <node>` is
      # membership in the key set the fold iterates, and an empty class list is the fold's skip.
      _addressedNodesCheck =
        className:
        builtins.foldl' (
          acc: nodeName:
          if !(nodes ? ${nodeName}) then
            throw "gen-delivery: realize: extraModules.${className} addresses node ${nodeName}, which the projection does not carry — the extras would be dropped"
          else if (nodes.${nodeName}.classes.${className} or [ ]) == [ ] then
            throw "gen-delivery: realize: extraModules.${className}.${nodeName} addresses a node with no declared ${className} content — a delivery class realizes only on declared content, so ${className} does not realize there and the extras would be dropped"
          else
            acc
        ) null (builtins.attrNames (extraModules.${className} or { }));

      # DECLARED CONTENT IS AN ADDRESS TOO, AND IT REFUSES BY THE SAME RULE. A node's non-empty
      # `classes.<c>` addresses class <c>'s terminal exactly as `extraModules.<c>.<node>` does, so a
      # class with content and no terminal refuses by name rather than dropping its content. The
      # predicate is the fold's own: membership in `terminals`, and an empty list is the fold's skip.
      # Forced AT THE ROOT, beside `_extraModulesCheck`, because like R1 it has no owning spine: the
      # class it refuses is exactly the one `realized` never visits, so a spine placement leaves
      # `realized.<c> or …` and `attrNames realized` reading the drop silently. The result's WHNF
      # therefore forces the projection's node keys and each node's class SET; terminal-first, it
      # never reads the list of a class that has a terminal, a content element, or a terminal.
      _contentCheck = builtins.foldl' (
        acc: nodeName:
        builtins.foldl' (
          acc': className:
          if !(terminals ? ${className}) && nodes.${nodeName}.classes.${className} != [ ] then
            throw "gen-delivery: realize: node ${nodeName} carries declared ${className} content, and class ${className} has no terminal — the content would be dropped"
          else
            acc'
        ) acc (builtins.attrNames nodes.${nodeName}.classes)
      ) null (builtins.attrNames nodes);

      # The class-major fold. `realized` is self-referential: a node's `extent` is
      # `realized.<class>`, the same set being built — lazy, so forcing one node's artifact never
      # forces a peer's (the spine is only the class's node keys, populated by `listToAttrs` names).
      # It iterates `terminals`, so it never visits a class with no terminal: `_contentCheck` is what
      # stops such a class's content vanishing here.
      realized = builtins.mapAttrs (
        className: terminal:
        builtins.seq (_addressedNodesCheck className) (
          builtins.listToAttrs (
            builtins.concatMap (
              nodeName:
              let
                nc = nodes.${nodeName};
                classModules = nc.classes.${className} or [ ];
              in
              if classModules == [ ] then
                [ ]
              else
                [
                  {
                    name = nodeName;
                    value =
                      let
                        contributions = {
                          projection = nc.bindings;
                          global = bindings;
                          refinement = refinements.${nodeName} or { };
                        };
                        mergedBindings = algebra.record.foldLayers {
                          layers = map (l: contributions.${l}) layerOrder;
                        };
                      in
                      terminal (
                        {
                          name = nodeName;
                          modules = classModules;
                          bindings = mergedBindings;
                          extent = realized.${className};
                          extraModules = (extraModules.${className} or { }).${nodeName} or [ ];
                        }
                        # The carriage side of the passthrough, renamed. The weld that once tied this
                        # emitted key to the entry's field name is already split, so the target-facing
                        # key a class module reads is derived from nothing here and stays whatever the
                        # consumer put INSIDE the channel.
                        // (if nc ? passthrough then { passthrough = nc.passthrough; } else { })
                      );
                  }
                ]
            ) (builtins.attrNames nodes)
          )
        )
      ) terminals;
    in
    builtins.seq _layerOrderCheck (
      builtins.seq _extraModulesCheck (builtins.seq _contentCheck realized)
    );
  # `forward` — the first forwarding slice, `project → forward → realize` (lib/forward.nix).
  inherit
    (import ./forward.nix {
      inherit
        prelude
        graph
        identity
        scope
        ;
    })
    forward
    ;
in
{
  inherit project forward realize;

  # The layer declaration, published. An order that ships as a default is only a declaration if a
  # consumer can read it; one that can only be overridden is an implicit order with a hatch.
  inherit defaultLayerOrder;
}
