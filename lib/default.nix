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
  # shape. The two limbs do two jobs. Limb 1 KEYS the projection: every node's `classes`,
  # `elementIds` and `instanceIds` carry one key per declared delivery class, read off the
  # declaration and never off content, so asking for one class decides no other. Limb 2 FILLS each
  # list and drives `realize`: an entry is an element of class `a`'s list iff it carries content
  # there, and a class with none is `[ ]`. A key is a delivery class iff:
  #
  #   1. it is DECLARED `category = "class"`. The CATEGORY is read through gen-aspects' single
  #      classification surface, `keyCategory`, and never re-derived here. The CANDIDATE KEYS are
  #      enumerated here, as the names of `cnf.keySemantics`, whose absence reads as `{ }`,
  #      gen-aspects' own default for that field; and an entry delivers to it iff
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
  declaredClassesOf =
    cnf:
    let
      category = aspects.keyCategory cnf;
    in
    builtins.filter (k: category k == "class") (builtins.attrNames (cnf.keySemantics or { }));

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
  # The algebra a guard's condition is a term of, read for the names a condition tests.
  guardTerms = algebra.term identity.hashIdentity;
  # A reached parametric node is delivered through its instances (ADR-0010 section 4(a)), and is no
  # edge where the relation DECLINED it (its condition resolved FALSE there). A first-order guard the
  # relation neither lists nor declined in a handed scope is undecided there, and refuses.
  # `tests`: the coordinates its condition tests, so that a misspelt name is read in the message.
  undecidedReachRefusal =
    node: id: inst: tests:
    "gen-delivery: project: node '${node}' reaches parametric aspect '${id}'"
    + (if inst == null then "" else " inside instance '${inst}'")
    + ", and the instance relation neither lists an instance of it there nor declined it: either the "
    + "relation never walked it there (it was minted over other members or another tree than project "
    + "reads), or its condition tests a coordinate that no entry of the relation's `suppliers` supplies"
    + (
      if tests == [ ] then
        ""
      else
        "; it tests `${builtins.concatStringsSep "`, `" tests}`: correct a misspelt name, or supply the one left out"
    );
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
  instancesShapeRefusal = "gen-delivery: project: instances must be gen-aspects' instance relation { byNode; vertices; instantiates; reaches; nestedAt; declined = { reaches; nestedAt; }; containment; innermost; cut; }, each an attrset (`cut` is `null` when nothing is cut)";
  # A record of what was cut, written by hand, is read as gen-aspects writes it or refused where it is read.
  cutRecordRefusal =
    node: what:
    "gen-delivery: project: the instance relation's `cut.${node}` must be { decided = { <place> = [ <aspect id> ]; }; "
    + "pending = { <place> = [ <aspect id> ]; }; }, `{ }` where nothing was stopped; ${what}";
  # A list of aspects not to visit is read by the relation alone. Where none says what it stopped, the
  # content would be delivered as if nothing were written.
  cutUnansweredRefusal =
    node: id: k:
    "gen-delivery: project: ${
      if node == null then "" else "node '${node}': "
    }aspect '${id}' lists aspects under '${k}', which are not to "
    + "be visited below it, and no instance relation says what that stops: hand `instances`, gen-aspects' "
    + "`instancesFor` over the same `cnf` and aspects, with this node among its scopes";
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
  # A function written in one of several equal copies of a named value has no node of its own.
  unplacedRefusal =
    id:
    "gen-delivery: project: '${id}' stands in a copy of a named value that another copy repeats, so no node of the "
    + "tree answers for it. Hand `instances`, gen-aspects' instance relation, which applies it where it is reached";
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
  # keyed, in `classes`, `elementIds` and `instanceIds` alike, by the node's DECLARED delivery
  # classes, `[ ]` where a class has no content there. The populated classes are a query over the
  # lists, `classes.<c> != [ ]`, never a key set.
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
  # that refuses by name. The refusal reads content, so it sits on the delivery class's list (the
  # owner of the merge, as `_addressedNodesCheck` sits on its class's), never on the node entry: a
  # `bindings` read forces no closure, and a read of another class does not refuse.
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
  #      member, or a relation over another tree), or its condition was refused (R: it tests a
  #      coordinate that no supplier of the relation supplies);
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
    rooted: exact: cnf: published: opts: instances: order: handed: values:
    let
      # A member the scope itself cuts is none.
      nodes =
        if !cutting then
          handed
        else
          builtins.mapAttrs (
            n: inst:
            if inst ? aspects && hasCuts n then
              inst // { aspects = builtins.filter (k: !(isCut n "" (memberId n k))) inst.aspects; }
            else
              inst
          ) handed;
      # Per declaration, shared by the receiver queries. This part has no applied instance ids.
      declarations = builtins.listToAttrs (
        map (k: {
          name = published.nodeIdOf.${k};
          value = published.registry.${k};
        }) (builtins.attrNames published.registry)
      );
      readSites = aspects.includeSitesOfInstance (
        cnf // { __suppliedSites = if cutting then "cuts" else true; }
      ) (values.aspects or { });
      declarationSites = readSites {
        vertices = builtins.mapAttrs (_: entry: { inherit entry; }) declarations;
      };
      facts =
        if !rooted then
          published
        else
          {
            inherit (published) nodeIdOf;
            nodeData = declarations;
            includeSitesOf = builtins.mapAttrs (id: _: declarationSites id) declarations;
            parentOf = { };
          };
      # The fields of a row. `undecided` and `occurrences` may be absent: a relation made by hand need not say them.
      rowFields = [
        "declined"
        "instantiates"
        "nestedAt"
        "openParts"
        "outranked"
        "reaches"
        "sites"
        "supplied"
        "undecided"
        "vertices"
      ];
      rowShapes = [
        rowFields
        (builtins.filter (f: f != "undecided") rowFields)
        (builtins.filter (f: f != "supplied") rowFields)
        (builtins.filter (f: f != "undecided" && f != "supplied") rowFields)
      ];
      rows = builtins.mapAttrs (
        n: _:
        let
          r = instances.byNode.${n} or null;
        in
        if r == null then
          {
            vertices = { };
            instantiates = { };
            sites = { };
            reaches = { };
            nestedAt = { };
            declined = {
              reaches = [ ];
              nestedAt = { };
            };
            outranked = { };
            openParts = { };
          }
        else if
          builtins.isAttrs r && builtins.elem (builtins.attrNames (removeAttrs r [ "occurrences" ])) rowShapes
        then
          if (r.supplied or { }) == { } then r else r // { supplied = suppliedAt r; }
        else
          throw instancesShapeRefusal
      ) nodes;
      reachesAt =
        n:
        let
          reaches = rows.${n}.reaches;
        in
        if builtins.isAttrs reaches then reaches else throw (edgesNotAttrsRefusal n reaches);
      guardAt =
        id:
        if rooted && !(declarations ? ${id}) then
          true
        else
          aspects.isGuardLeaf (facts.nodeData.${id} or (throw (unplacedRefusal id)));
      # ── ONE DECLARED KEY SET, ONE CONTENT DECISION PER (FACTS VERTEX, CLASS) ──
      # Bound once: each `aspects.keyCategory cnf` application re-runs gen-aspects' whole cnf door.
      declaredClasses = declaredClassesOf cnf;
      # ── WHAT IS CUT IS THE RELATION'S ANSWER ──
      # An aspect that is not to be visited below another is stopped by gen-aspects' walk, which knows the way
      # to each place. The relation says per scope and place which targets no visit followed (`decided`), and
      # which of them none would follow behind a guard that nothing decided (`pending`); here they are read,
      # before any instance is asked for, and never computed again. Whether anything is cut at all is asked
      # once per projection (`cutting`), so a tree without cuts takes the same steps as before.
      cutting = instances.cut != null;
      cutKeys = builtins.filter (
        k:
        let
          r = builtins.tryEval (cnf.keySemantics.${k}.category or null == "cut");
        in
        r.success && r.value
      ) (builtins.attrNames (cnf.keySemantics or { }));
      # A node's record, and the two maps in it, each checked where it is first read: a peer's record, and a map
      # nobody asks for, stay unread. An empty map is an answer.
      cutRecord =
        nodeName:
        let
          c = instances.cut.${nodeName};
        in
        if c ? decided && c ? pending then
          c
        else
          throw (
            cutRecordRefusal nodeName (
              if builtins.isAttrs c then
                "it lacks `${if c ? decided then "pending" else "decided"}`"
              else
                "got ${builtins.typeOf c}"
            )
          );
      cutMap =
        nodeName: field: v:
        if !(builtins.isAttrs v) then
          throw (cutRecordRefusal nodeName "`${field}` is ${builtins.typeOf v}")
        else
          builtins.mapAttrs (
            place: ids:
            if builtins.isList ids && builtins.all builtins.isString ids then
              ids
            else
              throw (
                cutRecordRefusal nodeName "`${field}.\"${place}\"` is ${
                  if builtins.isList ids then "a list that holds something other than an id" else builtins.typeOf ids
                }"
              )
          ) v;
      # Asked once per node: `null` where nothing was stopped, and every step below is the plain one.
      stopped = builtins.mapAttrs (
        n: c:
        if c ? decided && c ? pending && c.decided == { } then
          null
        else
          cutMap n "decided" (cutRecord n).decided
      ) instances.cut;
      stoppedBehind = builtins.mapAttrs (n: _: cutMap n "pending" (cutRecord n).pending) instances.cut;
      hasCuts = nodeName: cutting && nodeName != null && stopped.${nodeName} or null != null;
      hasCutsBehind =
        nodeName: cutting && instances.cut ? ${nodeName} && (cutRecord nodeName).pending != { };
      isCut =
        nodeName: place: id:
        hasCuts nodeName && builtins.elem id (stopped.${nodeName}.${place} or [ ]);
      isCutBehind =
        nodeName: place: id:
        builtins.elem id (stoppedBehind.${nodeName}.${place} or [ ]);
      # The place an item is written at, as the relation spells it: an id, and `/includes/<i>` per level of
      # inline content. A kept copy stands at its own place and at those of the copies it was found equal to.
      placeIn =
        anchor: pos: anchor + builtins.concatStringsSep "" (map (i: "/includes/${toString i}") pos);
      cutPlaceOf =
        item:
        let
          w = writtenAt item;
        in
        if rooted || item.inst != null then
          placeIn (anchorOf item) item.pos
        else
          placeIn w.host (w.base ++ w.pos);
      placesOf =
        item:
        if (item.places or null) != null then
          item.places
        else
          [
            {
              place = cutPlaceOf item;
              inherit (item) inst;
            }
          ];
      # The places of an item from which this include is followed. A part is its holder's own content and
      # names no aspect that could be cut.
      liveAt =
        nodeName: item: site:
        if site.part or false then
          placesOf item
        else
          builtins.filter (p: followedAt nodeName p site.target) (placesOf item);
      # Whether an include is followed from a place. That of a repeat has `lists`, its aspects with the places the
      # repeat writes them at: only what it lists is followed there, at the same position or, where it has another
      # aspect at that one, at any of its own.
      followedAt =
        nodeName: p: id:
        let
          at = p.lists.${id} or [ ];
        in
        if !(p ? lists) || builtins.elem p.place at then
          !(isCut nodeName p.place id)
        else
          builtins.any (place: !(isCut nodeName place id)) at;
      # What an element's sites hold at a node with cuts: the include targets not stopped at their place, and
      # its named content by `nameOf`, whose own sites are read here too.
      followedIn =
        nodeName: nameOf: place: sites:
        builtins.concatLists (
          prelude.imap0 (
            i: s:
            let
              inside = "${place}/includes/${toString i}";
            in
            if s.kind == "local" then
              if !(s.part or false) && isCut nodeName place s.target then [ ] else [ s.target ]
            else if s.kind == "content" then
              nameOf inside s ++ followedIn nodeName nameOf inside s.sites
            else
              [ ]
          ) sites
        );
      staticFollowed =
        nodeName: v:
        if !(facts.nodeData ? ${v}) || inClass.${v} || isAnon.${v} then
          [ ]
        else
          followedIn nodeName (_: s: if s ? target then [ s.target ] else [ ]) v facts.includeSitesOf.${v};
      # The membership query at a node with cuts: the lifted graph's names and labels, its edges read at each
      # place, so its answers name what `lifted`'s do.
      membersUnder =
        nodeName:
        (scope.resolve
          {
            inherit wf;
            dataFilter = _: true;
          }
          {
            node = id: {
              inherit id;
              parent = null;
            };
            get =
              v: attr:
              if attr == "marks" then
                [ ]
              else if v == rid nodeName then
                if attr == "edges-members" then
                  map (memberId nodeName) (nodes.${nodeName}.aspects or [ ])
                else if attr == "edges-reaches" then
                  map (occ nodeName) (listed (instances.reaches.${nodeName} or null))
                else
                  [ ]
              else if occs ? ${v} then
                if attr == "edges-includes" then
                  staticTargets (
                    followedIn nodeName (at: s: if s ? target then [ at ] else [ ]) occs.${v}.iid (
                      sitesOfInstance occs.${v}.iid
                    )
                  )
                else if attr == "edges-nested" then
                  map (occ nodeName) (listed (nestedOf nodeName occs.${v}.iid))
                else
                  [ ]
              else if
                attr == "edges-includes" && facts.nodeData ? ${v} && !(aspects.isGuardLeaf facts.nodeData.${v})
              then
                staticFollowed nodeName v
              else
                [ ];
          }
          (rid nodeName)
        ).answers;
      # `undecided.behind` where something is cut: the closure over the undecided aspects, less what would be
      # stopped there although every function ran. A guard's place is its own for all that it writes.
      behindUnder =
        nodeName: roots: items: table: sitesHere:
        let
          targets =
            place: elems: sites:
            builtins.concatLists (
              prelude.imap0 (
                i: site:
                let
                  elem = builtins.elemAt elems i;
                  inside = place // {
                    ${if place.fixed then null else "at"} = "${place.at}/includes/${toString i}";
                  };
                in
                if site.kind == "local" then
                  if place.all or false || !(isCutBehind nodeName place.at site.target) then
                    [
                      {
                        key = site.target;
                        entry = elem;
                      }
                    ]
                  else
                    [ ]
                else if site.kind == "content" && site ? target then
                  [
                    {
                      key = site.target;
                      entry = elem;
                      inherit (site) sites;
                      place = inside;
                    }
                  ]
                  ++ (if k2OfId site.target != null then targets inside (elem.includes or [ ]) site.sites else [ ])
                else if site.kind == "content" then
                  targets inside (elem.includes or [ ]) site.sites
                else
                  [ ]
              ) sites
            );
          open =
            k:
            builtins.filter (x: builtins.elem x.key items.${k}.aspects) (
              targets {
                at = "";
                fixed = true;
                all = true;
              } ((contentOf table.${k}).includes or [ ]) (sitesHere table.${k})
            );
          next =
            x:
            let
              id = x.key;
              declared = facts.nodeData ? ${id};
              entry = if declared then facts.nodeData.${id} else x.entry;
              sites =
                if x ? sites then
                  x.sites
                else if declared then
                  facts.includeSitesOf.${id}
                else
                  aspects.includeSitesOfInstance cnf (values.aspects or { }) { vertices.${id}.entry = entry; } id;
              isGuard = aspects.isGuardLeaf entry;
            in
            {
              inherit sites;
              links =
                if k2OfId id != null && !isGuard then
                  [ ]
                else
                  targets (x.place or {
                    at = id;
                    fixed = isGuard;
                  }
                  ) (entry.includes or [ ]) sites;
            };
        in
        builtins.listToAttrs (
          map
            (
              x:
              let
                v = next x;
              in
              {
                name = x.key;
                value = {
                  aspects = map (r: r.key) v.links;
                  opaque = opaqueIn v.sites;
                };
              }
            )
            (
              builtins.genericClosure {
                startSet =
                  (map (key: { inherit key; }) roots.aspects) ++ builtins.concatMap open (builtins.attrNames items);
                operator = x: (next x).links;
              }
            )
        );
      # A holder's list where no record answers it. `null` where there is none.
      unanswered =
        entry:
        let
          ks = builtins.filter (k: builtins.isAttrs entry && (entry.${k} or [ ]) != [ ]) cutKeys;
        in
        if ks == [ ] then null else builtins.head ks;
      # The first list below a declaration, or in an instance's body, that is not empty: `{ at; key; }`.
      listAt =
        item:
        prelude.findFirst (x: x.key != null) null (
          map (i: {
            at = if i.id == null then anchorOf i else i.id;
            key = unanswered (contentOf i);
          }) ([ item ] ++ contentTree item)
        );
      staticListAt = builtins.mapAttrs (
        v: _: if aspects.isGuardLeaf facts.nodeData.${v} then null else listAt (nodeItem v)
      ) facts.nodeData;
      # What a node reaches, refused where something in it cuts and no record says what that stops.
      answeredAt =
        nodeName: reached:
        if cutting && nodeName != null && instances.cut ? ${nodeName} then
          reached
        else
          let
            found = prelude.findFirst (x: x != null) null (
              map (
                v:
                if facts.nodeData ? ${v} then
                  staticListAt.${v}
                else if rooted && rows.${nodeName}.vertices ? ${v} then
                  listAt (rootedItem nodeName v)
                else if !rooted && isVertex v then
                  listAt (instItem v)
                else
                  null
              ) (builtins.attrNames reached)
            );
          in
          if found == null then reached else throw (cutUnansweredRefusal nodeName found.at found.key);
      declaredSet = prelude.genAttrs declaredClasses (_: null);
      # An entry's content decision per declared class it carries (limb 2): each a thunk, decided
      # only when that class is asked. A record of a facts vertex is shared by every node and table
      # over it, so its decision is made at most once per (vertex, class). Its names are the entry's
      # own (`attrNames entry`, the read limb 1 always made); no value is forced to make a key.
      # A record delivers class `a` iff `(r.has).${a} or false`: its shared decision, false where the
      # entry has no key, and a record with no `has` at all is a malformed record, never an empty one.
      # An applied entry's decision says more where the class value says a priority: gen-aspects' `classContentsOf`
      # record, which `delivered` ranks and settles.
      hasOf = aspects.classContentsOf false declaredSet;
      hasInList = aspects.classContentsOf true declaredSet;
      nothing.elements = [ ];
      # Per node: the authored classes keyed under each delivery class (`deliveryClasses`), the
      # identity shared by every node with no entry.
      authoredSelf = builtins.mapAttrs (a: _: [ a ]) declaredSet;
      authoredBy =
        nodeName:
        if opts ? deliveryClasses.${nodeName} then
          builtins.groupBy (a: opts.deliveryClasses.${nodeName}.${a} or a) declaredClasses
        else
          authoredSelf;
      # Two authored classes with content landing in one delivery class refuse where that class is
      # read, so the refusal stops that class alone.
      oneAuthored =
        nodeName: dc: as:
        if builtins.length as > 1 then throw (deliveryCollisionRefusal nodeName dc as) else as;
      # An applied instance body's sites, its anonymous content keyed under the instance id and each
      # named value keyed by its own sighting (gen-aspects `includeSitesOfInstance`).
      sitesOfInstance = readSites instances;
      at = pos: prelude.concatStringsSep "." (map toString pos);

      memberId =
        node: k:
        if !builtins.isString k then
          throw (memberNotIdentifierRefusal node k)
        else
          facts.nodeIdOf.${k} or (throw (memberUnknownRefusal node k));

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
      nestedOf =
        nodeName: v:
        if rooted then
          rows.${nodeName}.nestedAt.${v} or null
        else
          instances.nestedAt.${nodeName}.${v} or null;
      # The relation's own words for a reach it did not decide, where it has any (gen-aspects
      # `undecided`): read by a refusal alone, to say why.
      whyUndecided =
        nodeName: inst: id:
        if rooted then
          (
            if inst == null then
              rows.${nodeName}.undecided.reaches.${id} or null
            else
              rows.${nodeName}.undecided.nestedAt.${inst}.${id} or null
          )
        else if inst == null then
          instances.undecided.reaches.${nodeName}.${id} or null
        else
          instances.undecided.nestedAt.${nodeName}.${inst}.${id} or null;
      instancesAt =
        nodeName: inst: id:
        let
          scope = if inst == null then nodeName else inst;
          edges =
            if inst == null then
              (if rooted then rows.${nodeName}.reaches else instances.reaches.${nodeName} or null)
            else
              nestedOf nodeName inst;
          ids = if edges == null then null else edges.${id} or null;
          declined =
            if rooted then
              (
                if inst == null then
                  rows.${nodeName}.declined.reaches
                else
                  rows.${nodeName}.declined.nestedAt.${inst} or [ ]
              )
            else if inst == null then
              instances.declined.reaches.${nodeName} or [ ]
            else
              instances.declined.nestedAt.${nodeName}.${inst} or [ ];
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
          else if whyUndecided nodeName inst id != null then
            throw (whyUndecided nodeName inst id)
          # A placed guard is in no row: its condition is read off the whole tree, for the refusal alone.
          else if edges != null && published.nodeData ? ${id} && published.nodeData.${id} ? condition then
            throw (
              undecidedReachRefusal nodeName id inst (guardTerms.readCtxHeads published.nodeData.${id}.condition)
            )
          else
            throw (noInstanceRefusal nodeName id inst)
        else
          map (
            iid:
            let
              v = (if rooted then rows.${nodeName} else instances).vertices.${iid};
            in
            if !builtins.isString iid then
              throw (edgeIdNotStringRefusal scope id iid)
            else if !((if rooted then rows.${nodeName} else instances).vertices ? ${iid}) then
              throw (edgeVertexRefusal scope iid)
            else if !(builtins.isAttrs v && builtins.isAttrs (v.entry or null)) then
              throw (vertexNotRecordRefusal iid)
            else if
              ((if rooted then rows.${nodeName} else instances).instantiates.${iid} or null) != [ id ]
            then
              throw (edgeAspectRefusal scope id iid)
            else if rooted then
              rootedItem nodeName iid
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
      rootedItem =
        n: iid:
        instItem iid
        // {
          sourceNode = n;
          sites = rows.${n}.sites.${iid};
        };
      reach =
        nodeName: inst: id:
        if guardAt id then
          if rooted && inst == null && !settled.${nodeName} then
            builtins.seq (checkPlacedName nodeName id) (instancesAt nodeName inst id)
          else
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
          # THE KEY OF A COPY. A named value's item is keyed `[ "@" <name and its position> <n> ]`: the
          # receiver's `n`-th delivered copy of it (`tableFor` counts), and content below it by the index
          # path under that. It reads no class id, which another node's values can move.
          k2 =
            if !(site ? target) then
              null
            else if item.inst == null && !rooted then
              (if isClass.${site.target} or false then k2OfId site.target else null)
            else
              (site.info or { }).k2 or null;
          below = item ? k2 || item ? under;
          copyKey =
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
            else
              { };
          # The places of the named copies this position is written inside, outermost first.
          within = (item.within or [ ]) ++ (if item ? k2 then [ (placeOf item) ] else [ ]);
        in
        if
          !rooted && item.inst == null && !(item ? given) && site ? target && facts.nodeData ? ${site.target}
        then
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
          // copyKey
        else
          # An applied body's content (its id instance-relative), or an inline position that is no
          # node (no `target`: a named element, content past the depth budget), which keeps its
          # address and whose own sites refuse where read.
          let
            nm =
              if rooted && (k2 != null || below) then
                builtins.toJSON [
                  (anchorOf item)
                  pos
                ]
              else if lazy then
                addr
              else
                site.target or null;
          in
          {
            # The content of an edited copy is what stands in the copy, each element at its place there.
            key = if site ? target && !(item ? given) then [ nm ] else [ (anchorOf item) ] ++ pos;
            id = nm;
            cid = site.target or null;
            S = item.S or null;
            anchor = anchorOf item;
            host = if rooted && item.inst == null && k2 != null then site.target else hostOf item;
            base = baseOf item;
            inherit (item) inst;
            inherit pos;
            inherit (site) sites;
          }
          // (if rooted then { sourceNode = item.sourceNode or null; } else { })
          // (if item ? src then { inherit src; } else { })
          // (
            if item ? given then
              {
                inherit (item) given;
                givenSites = item.givenSites or item.sites;
              }
            else
              { }
          )
          // (
            if rooted && k2 != null then
              {
                sighting = true;
                digest = site.info.digest or null;
              }
            else if item ? given && k2 != null then
              { sighting = true; }
            else if !lazy && item.inst != null && site ? target && isClass.${nm} or false then
              {
                sighting = true;
                inherit (site.info) digest;
              }
            else
              { }
          )
          // copyKey;
      # THE FUNCTIONS WRITTEN IN AN INSTANCE'S BODY, BY PLACE. The first place that holds one carries the edge to all of them
      # (gen-aspects `partedSites`), and the delivered order follows it. The graph says of each place what is written
      # there, as the relation does for each occurrence (`parts`), here for any of them: `<instance>.<place> = [ <instance
      # of a function> ]`. Asked only of an instance that holds such functions (`byPlace`).
      partPlaces = builtins.mapAttrs (
        nodeName: _:
        let
          inherit (rowOf nodeName) occurrences;
        in
        builtins.mapAttrs
          (
            _: os:
            builtins.zipAttrsWith (_: ks: map (k: occurrences.${k}.instance) (builtins.concatLists ks)) (
              map (o: o.parts) os
            )
          )
          (
            builtins.groupBy (o: o.instance) (
              builtins.filter (o: o.instance != null) (builtins.attrValues occurrences)
            )
          )
      ) nodes;
      rowOf = nodeName: if rooted then rows.${nodeName} else instances.byNode.${nodeName} or { };
      byPlace =
        nodeName: item:
        item.inst != null
        && ((rowOf nodeName).vertices.${item.inst} or { }) ? parts
        && (rowOf nodeName) ? occurrences;
      # `succ` as the graph shows it. A copy that stands for several has what is written at the place of each.
      shown =
        nodeName: item:
        if !(byPlace nodeName item) then
          succ nodeName item
        else
          let
            inBody = builtins.concatStringsSep "" (map (j: "includes/${toString j}/") item.pos);
            copies =
              if cutting && (item.places or null) != null then
                map (p: {
                  places = partPlaces.${nodeName}.${p.inst} or { };
                  at = "${prelude.removePrefix "${p.inst}/" "${p.place}/"}";
                }) (builtins.filter (p: p.inst != null) item.places)
              else
                [
                  {
                    places = partPlaces.${nodeName}.${item.inst} or { };
                    at = inBody;
                  }
                ];
            known = builtins.listToAttrs (
              builtins.concatMap (
                c:
                map (name: {
                  inherit name;
                  value = true;
                }) (builtins.concatLists (builtins.attrValues c.places))
              ) copies
            );
          in
          let
            own = builtins.head (rowOf nodeName).instantiates.${item.inst};
            # of what the edge leads to, what stands at the site `i`
            writtenAt =
              i:
              let
                here = builtins.concatMap (c: c.places."${c.at}includes/${toString i}" or [ ]) copies;
              in
              builtins.filter (x: builtins.elem x.inst here);
            unplaced = builtins.filter (x: !(known ? ${toString x.inst}));
            # the edge holds the aspect itself as well, where the body names it
            itself = map (x: x.inst) (unplaced (reach nodeName item.inst own));
            brought = led: builtins.filter (x: !(builtins.elem x.inst itself)) (unplaced led);
          in
          builtins.concatLists (
            prelude.imap0 (
              i: site:
              let
                led = succAt nodeName item i site;
              in
              if site.kind == "local" && site.part or false then
                # and what other copies of it brought (`broughtTo`)
                writtenAt i led ++ (if item ? parts then brought led else [ ])
              # an include that names the aspect itself leads to none of them
              else if site.kind == "local" && site.target == own then
                unplaced led
              else if site.kind == "content" && site.part or false then
                led
                ++ writtenAt i (
                  succAt nodeName item i {
                    kind = "local";
                    target = own;
                    part = true;
                  }
                )
              else
                led
            ) (itemSites item)
          );
      # The successor rule, in site order: O's `includes` edges.
      succ = nodeName: item: builtins.concatLists (prelude.imap0 (succAt nodeName item) (itemSites item));
      succAt =
        nodeName: item: i: site:
        if cutting && site.kind == "local" && hasCuts nodeName && liveAt nodeName item site == [ ] then
          [ ]
        # gen-aspects refuses an edited copy in a tree with cuts, where the include is followed
        else if site ? edited && builtins.seq site.edited false then
          [ ]
        else if site.kind == "local" && unboundPlaced nodeName item.inst site.target then
          siteRefusal item i (site // { kind = "sealed"; })
        else if site.kind == "local" then
          # what a kept copy leads to here, for all its copies (`tableFor`)
          if cutting && (item.places or null) != null && site.target != "" then
            reachFrom nodeName (liveAt nodeName item site) site.target
          else
            item.parts.${site.target} or (reach nodeName item.inst site.target)
        else if site.kind == "content" then
          [ (contentItem (item // { S = item.S or reachedByOf.${nodeName}; }) i site) ]
        else if site.kind == "sealed" then
          undecidedPart nodeName item (siteRefusal item i site)
        else
          siteRefusal item i site;
      # What a copy that stands for several leads to under cuts: what each place that follows the include
      # leads to there, once.
      reachFrom =
        nodeName: places: id:
        map (x: x.i) (
          builtins.genericClosure {
            startSet = map (i: {
              key = i.id;
              inherit i;
            }) (builtins.concatMap (p: reach nodeName p.inst id) places);
            operator = _: [ ];
          }
        );
      # A part the relation left undecided in an applied body is refused in the relation's words. `instantiates`
      # names the declaration the part is an instance of.
      undecidedPart =
        nodeName: item: refusal:
        let
          of =
            if item.inst == null then
              [ ]
            else
              (if rooted then rows.${nodeName} else instances).instantiates.${item.inst} or [ ];
          why = if of == [ ] then null else whyUndecided nodeName item.inst (builtins.head of);
        in
        if why != null then throw why else refusal;
      # A placed guard is for whom the one who includes it is. The node's own static closure leads to it here (its members,
      # through static nodes and inline content), and for what an instance leads to the relation says so: an edge, a
      # decline or a reason. Of one that the relation says nothing of, no condition decided it, and its site refuses as
      # sealed (`unboundPlaced`).
      ownStatic = builtins.mapAttrs (
        nodeName: _:
        builtins.listToAttrs (
          map
            (x: {
              name = x.key;
              value = true;
            })
            (
              builtins.genericClosure {
                startSet = map (k: { key = memberId nodeName k; }) (nodes.${nodeName}.aspects or [ ]);
                operator =
                  x:
                  if guardAt x.key then
                    [ ]
                  else if cutting && hasCuts nodeName then
                    map (k: { key = k; }) (
                      if rooted then
                        followedIn nodeName (_: _: [ ]) x.key facts.includeSitesOf.${x.key}
                      else
                        staticFollowed nodeName x.key
                    )
                  else
                    map (k: { key = k; }) (edgesOf x.key);
              }
            )
        )
      ) nodes;
      placedGuard = id: if rooted then !(declarations ? ${id}) else (facts.placedGuards or { }) ? ${id};
      placedOf =
        let
          of = builtins.concatMap (
            s:
            if s.kind == "content" then
              of s.sites
            else if s.kind == "local" && !(declarations ? ${s.target}) then
              [ s.target ]
            else
              [ ]
          );
        in
        of;
      placedIn = builtins.mapAttrs (_: placedOf) facts.includeSitesOf;
      unboundPlaced =
        nodeName: inst: id:
        inst == null
        && id != ""
        && placedGuard id
        && !(ownStatic.${nodeName} ? ${id})
        # or the relation decided it for the node, or says why it did not
        && !((if rooted then rows.${nodeName}.reaches else instances.reaches.${nodeName} or { }) ? ${id})
        && !(builtins.elem id (
          if rooted then rows.${nodeName}.declined.reaches else instances.declined.reaches.${nodeName} or [ ]
        ))
        && whyUndecided nodeName null id == null;
      # The ordered walk and shared reach must acknowledge or refuse the same site.
      siteRefusal =
        item: i: site:
        let
          named = if item.id == null then anchorOf item else item.id;
          hostAt = at (baseOf item ++ item.pos ++ [ i ]);
        in
        if site.kind == "element" && opts ? handledElements.${site.tag} then
          [ ]
        else if site.kind == "element" then
          throw "gen-delivery: project: aspect '${named}'${inlineIn named (hostOf item)} has unhandled include element '${site.tag}' at position ${hostAt}"
        else if site.kind == "foreign" then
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
        p != null
        && builtins.any (s: s.kind == "content" && (s.target or null) == v) facts.includeSitesOf.${p}
      ) facts.nodeData;
      # ── STRATUM M: THE ONE GRAPH, LIFTED, AND THE RECEIVER-ROOTED MEMBERSHIP QUERY ──
      # One evaluated `scope` per `project` call, shared by every receiver (gen-bind's crossing
      # adapter set lifts the same way), queried through the one calculus, gen-scope's `resolve`
      # (ADR-0006, ADR-0010 §1). Its answer set is the node's projection, and the vertex set of the
      # node's order scope (stratum O, below).
      # Vertices: each receiver (keyed `toJSON [ <node> ]`, a key space no hash identity enters),
      # each facts node (anonymous declarations included), each instance AT A NODE (keyed
      # `toJSON [ <node> <iid> ]`, one per node that reaches the instance), and each applied body's
      # anonymous content (`<iid>/includes/<i>`), shared by every node that has the instance. Edges, every one a fact of an earlier stratum:
      #   members  receiver → each member's facts id
      #   reaches  receiver → every instance the relation lists at its scope, at this node
      #   includes facts node, instance at a node or applied-body content → each local target and each
      #            anonymous declaration at its sites, through inline content that is no node (static
      #            targets; at a facts node also the guard declarations reached at node scope)
      #   nested   instance at a node → the instances, at the same node, that the relation lists
      #            inside it (`nestedAt.<node>.<iid>`)
      # Edges are total over malformed relation shapes: the named doors fire in O's edges.
      rid = n: builtins.toJSON [ n ];
      isVertex = v: builtins.isString v && instances.vertices ? ${v};
      localTargets =
        sites:
        builtins.concatMap (
          s:
          if rooted && s.kind == "content" then
            localTargets s.sites
          else if s.kind == "content" && s ? target && inClass.${s.target} or false then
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
      # instance id's prefix, disjoint from facts ids, instances at a node and receivers): its sites and its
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
        builtins.concatMap (v: contentSitesOf v (sitesOfInstance v)) (builtins.attrNames instances.vertices)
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
      # ONE shared lift: an instance vertex is lifted once per node that reaches it, as
      # `[ node iid ]`, so the per-node nested edges are edges of one receiver-independent graph and
      # the lift is linear in those pairs.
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
            at = instances.nestedAt.${n} or { };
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
        ) (builtins.attrNames nodes)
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
      # Use the same four edge labels as lifted, here through the receiver's index. Inline positions belong to
      # their containing entry. A query follows their local exits without asking for a class id.
      # A supplied parent can itself have been reached at another written place.
      isContent = site: site.kind == "content";
      suppliedAt =
        row:
        let
          selected = builtins.mapAttrs (
            id: place:
            let
              inherit (place) holder pos;
              parent = selected.${holder}.given or row.vertices.${holder}.entry or declarations.${holder};
              given = builtins.foldl' (entry: i: builtins.elemAt entry.includes i) parent pos;
            in
            {
              inherit given;
              # A copy of a named value is known by what the declaration's reader says of its element.
              sites =
                if builtins.any isContent place.sites then
                  readSites {
                    vertices.${id} = {
                      entry = given;
                      supplied = true;
                    };
                  } id
                else
                  place.sites;
            }
          ) (row.supplied or { });
        in
        selected;
      membership =
        let
          exits = builtins.concatMap (
            s:
            if s.kind == "local" then
              [ s.target ]
            else if s.kind == "content" then
              exits s.sites
            else
              [ ]
          );
          # What a declaration leads to, once for every receiver.
          staticExits = builtins.mapAttrs (_: exits) facts.includeSitesOf;
          # Only this receiver enters the query. Its root is r and every vertex starts with v.
          vertex = id: "v${id}";
          untag = address: builtins.substring 1 (-1) address;
          reader = n: {
            node = id: {
              inherit id;
              parent = null;
            };
            get =
              address: attr:
              let
                root = address == "r";
                v = untag address;
                row = rows.${n};
                links =
                  edges:
                  builtins.concatMap (
                    xs:
                    if builtins.isList xs then
                      builtins.filter (id: builtins.isString id && row.vertices ? ${id}) xs
                    else
                      [ ]
                  ) (builtins.attrValues edges);
                applied = row.vertices ? ${v};
                static = id: facts.nodeData ? ${id} && !(aspects.isGuardLeaf facts.nodeData.${id});
                next =
                  if cutting && hasCuts n then
                    if applied then
                      builtins.filter static (followedIn n (_: _: [ ]) v row.sites.${v})
                    else if static v then
                      followedIn n (_: _: [ ]) v facts.includeSitesOf.${v}
                    else
                      [ ]
                  else if applied then
                    builtins.filter static (exits row.sites.${v})
                  else if static v then
                    if row ? supplied.${v} then exits row.supplied.${v}.sites else staticExits.${v}
                  else
                    [ ];
              in
              if attr == "marks" then
                [ ]
              else
                map vertex (
                  if root then
                    if attr == "edges-members" then
                      map (memberId n) (nodes.${n}.aspects or [ ])
                    else if attr == "edges-reaches" then
                      links (reachesAt n)
                    else
                      [ ]
                  else if attr == "edges-includes" then
                    next
                  else if attr == "edges-nested" && applied then
                    links (
                      let
                        e = row.nestedAt.${v} or { };
                      in
                      if builtins.isAttrs e then e else throw (edgesNotAttrsRefusal v e)
                    )
                  else
                    [ ]
                );
          };
        in
        n:
        builtins.listToAttrs (
          map
            (answer: {
              name = untag answer.node;
              value = false;
            })
            (scope.resolve {
              inherit wf;
              dataFilter = _: true;
            } (reader n) "r").answers
        );
      # THE COPIES A RECEIVER INCLUDES. One closure by address; the first value that leads to an address is
      # its body here, and every other value for it must look the same: the same keys, the same list.
      plainKids =
        inBody: inCopy: holder: sites:
        builtins.concatLists (
          prelude.imap0 (
            i: site:
            let
              place = "${holder}/includes/${toString i}";
            in
            if site.kind == "local" then
              [
                (
                  if
                    site ? given
                    && (cutKeys == [ ] || !rooted)
                    && facts.nodeData ? ${site.target}
                    && !guardAt site.target
                  then
                    {
                      key = site.target;
                      inherit place;
                      inherit (site) given sites;
                    }
                  else
                    {
                      key = site.target;
                      inherit place;
                    }
                )
              ]
            else if site.kind == "content" && !rooted && !inBody && site ? target then
              [
                {
                  key = site.target;
                  sites = if inCopy then [ ] else site.sites;
                  inherit place;
                }
              ]
              # a copy can hold one element twice with two lists, so each is followed where it stands
              ++ (
                if inCopy || inClass.${site.target} or false then plainKids inBody inCopy place site.sites else [ ]
              )
            else if site.kind == "content" then
              plainKids inBody inCopy place site.sites
            else
              [ ]
          ) sites
        );
      declaredKids = builtins.mapAttrs (v: plainKids false false v) facts.includeSitesOf;
      closeOver =
        n: start:
        let
          row = if rooted then rows.${n} else instances;
          applied =
            edges:
            builtins.concatMap (
              xs:
              if builtins.isList xs then
                map (key: {
                  inherit key;
                  inst = true;
                }) (builtins.filter (id: builtins.isString id && row.vertices ? ${id}) xs)
              else
                [ ]
            ) (builtins.attrValues edges);
          kids =
            x:
            if x ? inst then
              builtins.filter (y: facts.nodeData ? ${y.key} && !guardAt y.key) (
                plainKids true false x.key (if rooted then row.sites.${x.key} else sitesOfInstance x.key)
              )
              ++ applied (
                if rooted then row.nestedAt.${x.key} or { } else instances.nestedAt.${n}.${x.key} or { }
              )
            else if x ? sites then
              plainKids false (x ? given) x.key x.sites
            else if facts.nodeData ? ${x.key} && !guardAt x.key then
              declaredKids.${x.key}
            else
              [ ];
          keys = x: builtins.attrNames (x.given or facts.nodeData.${x.key});
          shape =
            x:
            prelude.imap0 (i: site: [
              site.kind
              (
                if site.kind == "content" then
                  (builtins.elemAt (x.given or facts.nodeData.${x.key}).includes i).key or null
                else
                  site.target or null
              )
            ]) (x.sites or facts.includeSitesOf.${x.key});
          differs =
            first: x:
            if keys first != keys x then
              "keys"
            else if shape first != shape x then
              "includes"
            else
              null;
          walk =
            published.preorder
              {
                ends =
                  x:
                  if x ? sites then
                    x.sites == [ ]
                  else
                    !(x ? inst) && (!(facts.nodeData ? ${x.key}) || guardAt x.key || declaredKids.${x.key} == [ ]);
                below = x: _: up: {
                  kids = kids x;
                  inherit up;
                };
              }
              [
                {
                  kids =
                    map (key: { inherit key; }) start
                    ++ (
                      if n == null then [ ] else applied (if rooted then reachesAt n else instances.reaches.${n} or { })
                    );
                }
              ];
          met = builtins.filter (i: i ? name) walk;
          # each address with the edge that first led to it
          first = builtins.listToAttrs met;
          copied = builtins.any (e: e ? x && e.x ? given) walk;
          # Each later edge to an aspect that is here or there a copy, held to the body the aspect has.
          repeats =
            { x, ... }@e:
            let
              f = first.${x.key};
            in
            f.key != e.key
            && (f.x ? given || x ? given)
            && (
              let
                field = differs f.x x;
              in
              field == null
              || throw "gen-delivery: project: ${
                if n == null then "a receiver" else "receiver '${n}'"
              } reaches '${x.key}' at '${placeOfEdge f}' and '${placeOfEdge e}' with different ${field}. Declare the changed aspect separately, for example `aspects.fresh.nixos.marks = [ \"new\" ];`, then include `config.aspects.fresh`."
            );
          placeOfEdge = e: e.x.place or "member ${e.x.key}";
          # Whether an aspect was met twice, once as a copy: then the order of the members decides which body is here.
          ordered = copied && builtins.foldl' (any: e: e ? x && repeats e || any) false walk;
        in
        builtins.seq ordered {
          S = builtins.mapAttrs (_: _: false) first;
          bodies =
            if copied then
              builtins.listToAttrs (
                map (i: {
                  inherit (i) name;
                  value = i.value.x;
                }) (builtins.filter (i: i.value.x ? given) met)
              )
            else
              { };
          inherit ordered;
        };
      closureAt = builtins.mapAttrs (n: v: closeOver n (map (memberId n) (v.aspects or [ ]))) nodes;
      bodiesAt =
        n:
        if n == null then
          { }
        else if rooted then
          rows.${n}.supplied or { }
        else
          closureAt.${n}.bodies;
      reachedByOf = builtins.mapAttrs (
        n: _:
        if cutKeys != [ ] then
          answeredAt n (if rooted then membership n else reachedBy n)
        else if rooted then
          membership n
        else
          prelude.filterAttrs (v: _: !(facts.nodeData ? ${v}) || closureAt.${n}.S ? ${v}) (reachedBy n)
          // closureAt.${n}.S
      ) nodes;
      reachedBy =
        nodeName:
        let
          answers =
            if cutting && hasCuts nodeName then
              membersUnder nodeName
            else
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
      # A facts vertex's entries, shared by every table over it. Each item carries its content
      # decision per declared class (`has`), each forced only after its vertex's sites pass `succ`'s
      # refusals: the decisions, and the name read before them, refuse first.
      entriesAt = builtins.mapAttrs (
        v: _:
        map
          (
            i:
            entry (
              i
              // {
                has = builtins.seq refusedAt.${v} (
                  builtins.mapAttrs (_: x: builtins.seq refusedAt.${v} (aspects.hasClassContent x)) (
                    builtins.intersectAttrs declaredSet (contentOf i)
                  )
                );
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
      # a closure over the whole tree's sightings). What a dropped copy holds is dropped with it, except the
      # parts that it includes in another instance: a part for a user is ann's there and bob's here. The kept
      # copy leads to the parts of every copy that is the same (`broughtTo`), under a cut to what each still reaches
      # from where it is written (`copyPlaces`).
      tableFor =
        nodeName: S:
        let
          base = baseFor nodeName S;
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
                  find = earlier same g;
                in
                map (c: {
                  name = c.place;
                  value = find c 0;
                }) g
              ) (builtins.attrValues candidates)
            );
            same = if apart == { } then repeats else split.repeats;
            repeats = k: c: fate.${k.place} == null && sameItem k.i c.i && (!(k.i ? within) || !(gone k.i));
            # `find c 0`: the place of the first copy of `g` written before `c` that `is` says it is, or null.
            earlier =
              is: g:
              let
                find =
                  c: n:
                  if (builtins.elemAt g n).place == c.place then
                    null
                  else if is (builtins.elemAt g n) c then
                    (builtins.elemAt g n).place
                  else
                    find c (n + 1);
              in
              find;
            gone =
              i:
              if apart == { } then
                builtins.any (p: fate.${p} != null) (i.within or [ ])
              else
                builtins.any (p: split.dropped p i) (i.within or [ ]);
            delivered = c: fate.${c.place} == null && (!(c.i ? within) || !(gone c.i));
            # THE NAMES SET APART. Two copies in one instance, or two static ones, are compared by content, and
            # that may fail; copies in different instances are told apart by their digests. A name with such a
            # pair, and every name with a copy written inside a copy of one, has tables of its own (`split`), so
            # its comparison is asked by a question about it and by no other. The written places say which
            # names these are, and nothing is compared: a name's copies are read instance by instance. Only a
            # rooted reader asks for one name.
            apart =
              let
                next = last: c: if last == true || last == c.i.inst then true else c.i.inst;
                twin =
                  g:
                  builtins.length g > 1
                  && (
                    (builtins.head g).i.inst == (builtins.elemAt g 1).i.inst
                    || (builtins.length g > 2 && builtins.foldl' next false g == true)
                  );
                nameAt = builtins.listToAttrs (
                  map (c: {
                    name = c.place;
                    value = c.i.k2;
                  }) named
                );
                inside = builtins.groupBy (x: x.of) (
                  builtins.concatMap (
                    c:
                    map (p: {
                      of = nameAt.${p};
                      key = c.i.k2;
                    }) (c.i.within or [ ])
                  ) named
                );
              in
              if !rooted || !(builtins.any twin (builtins.attrValues candidates)) then
                { }
              else
                builtins.listToAttrs (
                  map
                    (x: {
                      name = x.key;
                      value = null;
                    })
                    (
                      builtins.genericClosure {
                        startSet = map (key: { inherit key; }) (
                          builtins.filter (k2: twin candidates.${k2}) (builtins.attrNames candidates)
                        );
                        operator = x: inside.${x.key} or [ ];
                      }
                    )
                );
            joint = if apart == { } then named else builtins.filter (c: !(apart ? ${c.i.k2})) named;
            # Where one id is delivered in several copies, how many of its earlier ones: the later copies'
            # `elementIds` entries say so (`eidOf`), and what is written in one carries its count.
            copyAtOf =
              ids:
              builtins.listToAttrs (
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
                ) (builtins.attrValues ids)
              );
            # Matching is local to a written position. Only an explicit element id needs a class ordinal.
            # Not rooted, `id` is the key `same` looks up. A lazy item's `id` is its address and it is alone
            # at its name; its class id (`cid`) would compute its content digest, which opens the whole value.
            idsOf = builtins.groupBy (c: if rooted then c.i.cid or c.i.id else c.i.id);
            byId = idsOf joint;
            candidates = if rooted then builtins.groupBy (c: c.i.k2) named else byId;
            # The delivered copies of each name and position, counted in reading order.
            numbered =
              copyAt: k2:
              prelude.imap0 (
                n: c:
                c
                // {
                  i = c.i // {
                    key = [
                      "@"
                      k2
                      n
                    ];
                    copy = copyAt.${c.place} or null;
                  };
                }
              );
            kept = builtins.concatLists (
              builtins.attrValues (
                builtins.mapAttrs (numbered (copyAtOf byId)) (
                  builtins.groupBy (c: c.i.k2) (builtins.filter delivered joint)
                )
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
                ) joint
              )
              // (if apart == { } then { } else split.alias);
            # The copies by place: those a repeat can stand for, and every one where a question or a cut asks for more.
            copyOf = builtins.listToAttrs (
              map (c: {
                name = c.place;
                value = c;
              }) (if apart == { } && !cutHere then kept else named)
            );
            again = c: c.i.inst != copyOf.${fate.${c.place}}.i.inst;
            # Whether the copy `r` counts for the delivered `k`: it repeats it, or it is the same and was dropped with
            # the copy around it. Such a one repeats nothing where it is read before `k`, so it is compared here. Of a
            # name set apart, copies in two instances are told apart by their digests, and whether the copy around
            # `r` was dropped is not asked: to ask would compare the copies around it, which are another name's. Of two
            # that are the same and stay, the later would repeat the earlier, so the answer would be yes.
            countsFor =
              k: r:
              if apart ? ${k.i.k2} && k.i.inst != r.i.inst then
                builtins.elem r.place (map (o: o.place) (split.elsewhere k))
              else
                fate.${r.place} == k.place
                || (
                  fate.${r.place} == null
                  && r.i ? within
                  && (apart != { } || gone r.i)
                  && (if apart ? ${k.i.k2} then split.alike k r else sameItem k.i r.i)
                );
            # What a copy itself includes for the instance it sits in: the target, and the key of the item it hangs on.
            # A named value written in the copy is a copy too, and says its own.
            partsIn =
              item:
              builtins.concatLists (
                prelude.imap0 (
                  i: site:
                  if site.kind == "content" then
                    let
                      c = contentItem item i site;
                    in
                    if c ? k2 then [ ] else partsIn c
                  else if
                    site.kind == "local"
                    && facts.nodeData ? ${site.target}
                    && aspects.isGuardLeaf facts.nodeData.${site.target}
                    && !(placedGuard site.target)
                  then
                    [
                      {
                        inherit (site) target;
                        on = ik item;
                      }
                    ]
                  else
                    [ ]
                ) (itemSites item)
              );
            listedAt =
              inst: id:
              (
                if inst == null then
                  (if rooted then rows.${nodeName}.reaches else instances.reaches.${nodeName} or { })
                else
                  nestedOf nodeName inst
              ).${id} or [ ];
            # THE PARTS A DELIVERED COPY LEADS TO FOR THE OTHERS: what it includes itself, in the instance of each copy
            # that counts for it. Said also where the node reaches the part by another way: whether it does can depend on
            # a comparison of another name's copies. An empty list may be a refusal, so it is never passed over.
            broughtTo =
              own: k:
              let
                parts = partsIn k.i;
                same = candidates.${if rooted then k.i.k2 else k.i.id};
                insts = builtins.attrValues (
                  builtins.mapAttrs (_: rs: (builtins.head rs).i.inst) (
                    builtins.groupBy (r: toString r.i.inst) (
                      if apart ? ${k.i.k2} then
                        split.elsewhere k
                      else
                        builtins.filter (r: r.i.inst != k.i.inst && countsFor k r) same
                    )
                  )
                );
              in
              # nothing is compared, and no digest read, where no part could come of it
              if !(builtins.any (r: r.i.inst != k.i.inst) same) || parts == [ ] || insts == [ ] then
                [ ]
              else
                builtins.concatMap (
                  p:
                  let
                    has = listedAt k.i.inst p.target;
                    known =
                      inst:
                      let
                        l = listedAt inst p.target;
                      in
                      l != [ ] && builtins.all (iid: builtins.elem iid has) l;
                  in
                  # under a cut the item's places say what it leads to (`reachFrom`)
                  if cutting && (own.${p.on}.places or null) != null then
                    [ ]
                  else
                    builtins.concatMap (
                      inst:
                      if known inst then
                        [ ]
                      else
                        map (part: p // { inherit inst part; }) (instancesAt nodeName inst p.target)
                    ) insts
                ) parts;
            # The instances in the order the node reaches them, every copy by its own way, breadth first. It
            # walks addresses and sites alone and makes no item.
            reached =
              let
                atInstance = iid: {
                  key = iid;
                  inst = iid;
                  sites = if rooted then rows.${nodeName}.sites.${iid} else sitesOfInstance iid;
                };
                atTarget =
                  inst: id:
                  if guardAt id then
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
            brought = builtins.concatMap (broughtTo own) kept;
            # Per item and target: the kept copy's parts and those the others bring, read off in the order their
            # instances are reached, never by an instance id.
            partsAt =
              inOrderOf: own: brought:
              let
                byItem = ps: builtins.mapAttrs (_: builtins.groupBy (p: p.target)) (builtins.groupBy (p: p.on) ps);
                holders = byItem brought;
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
                byInst = builtins.groupBy (p: toString p.inst) (keptParts ++ brought);
                inOrder = builtins.concatMap (k: byInst.${k} or [ ]) (inOrderOf byInst);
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
            withParts =
              inOrderOf: own: brought:
              if brought == [ ] then
                own
              else
                own // builtins.mapAttrs (k: parts: own.${k} // { inherit parts; }) (partsAt inOrderOf own brought);
            own = builtins.listToAttrs (
              (
                if cutHere || guardPlaces.inDoubt then
                  map (e: if e.value.inst == null then e else e // { value = guardPlaces.placed e.value; })
                else
                  (es: es)
              )
                (builtins.filter (e: !(e.value ? k2 || e.value ? under)) base)
              ++ builtins.concatMap (c: map placedEntry ([ c.i ] ++ unnamedBelow c.i)) kept
            );
            placedEntry = if cutHere then i: entry (copyPlaces.placed i) else entry;
            # ── THE GUARDS WRITTEN IN A COPY, UNDER CUTS ──
            guardPlaces = rec {
              # The guards written in place in the copies of aspects, which the relation names by where they stand: the copy
              # and the position in it. It applies none in the body of an instance.
              written = builtins.listToAttrs (
                builtins.concatMap (
                  c:
                  let
                    under =
                      pos: item:
                      builtins.concatLists (
                        prelude.imap0 (
                          i: s:
                          let
                            d = contentItem item i s;
                          in
                          if s.kind == "content" then
                            if d ? k2 then [ ] else under (pos ++ [ i ]) d
                          else if s.kind == "local" && placedGuard s.target then
                            [
                              {
                                name = s.target;
                                value = {
                                  copy = c;
                                  pos = pos ++ [ i ];
                                };
                              }
                            ]
                          else
                            [ ]
                        ) (itemSites item)
                      );
                  in
                  if c.i.inst == null then under [ ] c.i else [ ]
                ) named
              );
              relation = if rooted then rows.${nodeName} else instances;
              appliedTo = iid: relation.vertices.${iid}.formals or { inherit iid; };
              # The other copies that count for the one a guard is written in.
              others =
                g:
                builtins.filter (c: c.place != g.copy.place && countsFor g.copy c)
                  candidates.${if rooted then g.copy.i.k2 else g.copy.i.id};
              guardOf = iid: written.${declarationOf iid} or null;
              # The instances that stand for this one in the other copies: of a guard that includes the same, applied to the
              # same. What else the two say is not read and not told apart: they open the same includes for the same user.
              # This is no identity of guards, and serves nothing else.
              twins =
                g: iid: held:
                let
                  key = alikeKey iid held;
                in
                builtins.concatMap (c: if c.i.inst == null then alikeIn.${c.place}.${key} or [ ] else [ ]) (
                  others g
                );
              alikeKey =
                iid: held:
                builtins.toJSON [
                  (appliedTo iid)
                  held
                ];
              includedIn = iid: ways "" (if rooted then relation.sites.${iid} else sitesOfInstance iid);
              # Of several, one for each set of stopped includes speaks for all.
              alikeIn = builtins.mapAttrs (
                _: ids:
                builtins.mapAttrs
                  (
                    _: xs:
                    map (x: x.iid) (
                      if builtins.tail xs == [ ] then
                        xs
                      else
                        map builtins.head (
                          builtins.attrValues (builtins.groupBy (x: builtins.toJSON (stopsIn x.iid x.held)) xs)
                        )
                    )
                  )
                  (
                    builtins.groupBy (x: alikeKey x.iid x.held) (
                      builtins.concatMap (
                        id:
                        map (iid: {
                          inherit iid;
                          held = includedIn iid;
                        }) (listedAt null id)
                      ) ids
                    )
                  )
              ) (builtins.groupBy (id: written.${id}.copy.place) (builtins.attrNames written));
              stopsIn = iid: builtins.filter (w: isCut nodeName "${iid}${w.below}" w.target);
              # An instance of such a guard, and what is written in it, stands at the same place in each of its twins,
              # which is asked where something is cut at it.
              placed =
                item:
                let
                  own = placesOf item;
                  g = guardOf item.inst;
                  cut = copyPlaces.cutAt own;
                  whole = item.pos == [ ];
                  doubted = whole && inDoubt && !quiet;
                  sites = itemSites item;
                in
                # the guards are read only where something is cut at this one, or behind one of them
                if !(cut || doubted) || g == null then
                  item
                else if doubted && refuses g item.inst then
                  null
                else if cut then
                  item
                  // {
                    # read for the key, and handed on
                    inherit sites;
                    places =
                      own
                      ++ map (inst: {
                        inherit inst;
                        place = placeIn inst item.pos;
                      }) (twins g item.inst (if whole then ways "" sites else includedIn item.inst));
                  }
                else
                  item;

              # ── THE SAME GUARD WHERE THE RELATION APPLIED NONE ──
              # A guard in a function's body is answered for by the same one in a copy that an aspect writes: that one's
              # instances lead to all that it would. Not so where a cut stops something on the way, at the guard or
              # further behind it: whether the function's own way is cut too is not known, so the guard refuses.
              sealedIn =
                sites:
                builtins.any (
                  s: s.kind == "sealed" || (s.kind == "content" && !((s.info or { }) ? k2) && sealedIn s.sites)
                ) sites;
              # Whether a function writes one, read off the sites, in a tree that cuts at all. What one user's way stops
              # shows at no place that another user's follows, so a cut at a place of this node is no condition.
              inDoubt = cutting && builtins.any (c: c.i.inst != null && sealedIn (itemSites c.i)) named;
              # Nothing is stopped behind any guard that is written in place.
              quiet = !(stopsBehind (_: [ ]) (builtins.filter (iid: placedGuard (declarationOf iid)) applied));
              applied = builtins.concatMap (
                e: if e.value.inst != null && e.value.pos == [ ] then [ e.value.inst ] else [ ]
              ) base;
              declarationOf = iid: builtins.concatStringsSep "" (relation.instantiates.${iid} or [ ]);
              # Throws the refusal of the guard that is not answered for, where there is one. A copy in an instance that
              # counts for this one is equal to it, and has the same guard at the same position.
              refuses =
                g: iid:
                let
                  to = appliedTo iid;
                  open = builtins.filter (
                    c:
                    let
                      from = appliedTo c.i.inst;
                    in
                    c.i.inst != null && builtins.intersectAttrs from to == builtins.intersectAttrs to from
                  ) (others g);
                  refusal =
                    item: pos:
                    let
                      i = builtins.head pos;
                      site = builtins.elemAt (itemSites item) i;
                    in
                    if builtins.tail pos == [ ] then
                      siteRefusal item i site
                    else
                      refusal (contentItem item i site) (builtins.tail pos);
                in
                open != [ ]
                && delivered g.copy
                && stopsBehind (i: if i == iid then twins g iid (includedIn iid) else [ ]) [ iid ]
                && refusal (builtins.head open).i g.pos;
              # Whether a cut stops something on a way from these instances on. `twinsOf` are those an instance stands for:
              # what one of them still leads to is not stopped.
              stopsBehind =
                twinsOf: iids:
                builtins.any
                  (
                    x:
                    x.at.behind
                    || builtins.any (
                      s: builtins.all (t: isCut nodeName "${t}${s.below}" s.target) (twinsOf x.key)
                    ) x.at.stops
                  )
                  (
                    builtins.genericClosure {
                      startSet = map step iids;
                      operator = x: map step x.at.next;
                    }
                  );
              step = key: {
                inherit key;
                at = ofInstance key;
              };
              # What an instance leads to itself: the includes stopped in its body, whether anything is stopped behind
              # it, and the instances that come next. A guard behind an aspect is listed at the instance that the way comes
              # from, so one that is neither listed nor declined there was stopped for this user.
              ofInstance =
                iid:
                let
                  held = includedIn iid;
                  stopped = w: isCut nodeName "${iid}${w.below}" w.target;
                  live = builtins.partition (w: guardAt w.target) (builtins.filter (w: !(stopped w)) held);
                  through = map (w: ofAspect.${w.target}) live.wrong;
                  guardsNext = live.right ++ builtins.concatMap (x: x.guards) through;
                  declined =
                    (if rooted then relation.declined.nestedAt else relation.declined.nestedAt.${nodeName} or { })
                    .${iid} or [ ];
                in
                {
                  stops = builtins.filter stopped held;
                  behind =
                    builtins.any (x: x.stopped) through
                    || builtins.any (w: listedAt iid w.target == [ ] && !(builtins.elem w.target declined)) guardsNext;
                  next = builtins.concatMap (w: listedAt iid w.target) guardsNext;
                };
              # The same of an aspect, through the aspects behind it: one answer for all that lead to it.
              ofAspect = builtins.mapAttrs (
                id: _:
                let
                  read =
                    key:
                    let
                      held = builtins.partition (w: isCut nodeName "${key}${w.below}" w.target) (
                        ways "" facts.includeSitesOf.${key}
                      );
                    in
                    {
                      inherit key;
                      stopped = held.right != [ ];
                      live = builtins.partition (w: guardAt w.target) held.wrong;
                    };
                  reached = builtins.genericClosure {
                    startSet = [ (read id) ];
                    operator = x: map (w: read w.target) x.live.wrong;
                  };
                in
                {
                  stopped = builtins.any (x: x.stopped) reached;
                  guards = builtins.concatMap (x: x.live.right) reached;
                }
              ) (builtins.intersectAttrs S facts.nodeData);
              # The aspects these sites include, each with the place below the holder that writes it.
              ways =
                below: sites:
                builtins.concatLists (
                  prelude.imap0 (
                    i: s:
                    if s.kind == "local" then
                      [
                        {
                          inherit below;
                          inherit (s) target;
                        }
                      ]
                    else if s.kind == "content" then
                      ways "${below}/includes/${toString i}" s.sites
                    else
                      [ ]
                  ) sites
                );
              # What a dropped copy holds is answered for where the node has an equal copy of an aspect, whose guards the
              # relation applied: that it repeats, or that it counts for. In a copy of an aspect itself there is none to apply
              # unless the relation does not know the place, and then nothing answers.
              answered =
                item:
                let
                  c = copyAt.${prelude.last (copyPlaces.chainOf item)};
                  kept =
                    if fate.${c.place} != null then
                      [ copyAt.${fate.${c.place}} ]
                    else
                      builtins.filter (k: delivered k && countsFor k c) candidates.${if rooted then c.i.k2 else c.i.id};
                in
                if
                  builtins.any (s: s.kind == "sealed") item.sites
                  && (item ? k2 || item ? under)
                  && c.i.inst != null
                  && builtins.any (k: k.i.inst == null) kept
                then
                  reading.answered nodeName item
                else
                  item;
              copyAt = builtins.listToAttrs (
                map (c: {
                  name = c.place;
                  value = c;
                }) named
              );
            };
            # ── THE PLACES OF A COPY UNDER CUTS ──
            cutHere = cutting && hasCuts nodeName;
            copyPlaces = rec {
              body = c: [ c.i ] ++ unnamedBelow c.i;
              # The copy an item is, or is written in, and all it is written in.
              chainOf = i: (i.within or [ ]) ++ (if i ? k2 then [ (placeOf i) ] else [ ]);

              cutAt = builtins.any (p: stopped.${nodeName} ? ${p.place});
              # The aspects a copy lists itself, each with the places it writes them at. The place is built on the way
              # down, not read from each item, whose whole path it is.
              lists = builtins.mapAttrs (
                _: c:
                let
                  listed =
                    place: item:
                    builtins.concatLists (
                      prelude.imap0 (
                        i: s:
                        if s.kind == "local" then
                          [
                            {
                              inherit (s) target;
                              inherit place;
                            }
                          ]
                        else if s.kind == "content" then
                          let
                            d = contentItem item i s;
                          in
                          if d ? k2 then [ ] else listed "${place}/includes/${toString i}" d
                        else
                          [ ]
                      ) (itemSites item)
                    );
                in
                builtins.mapAttrs (_: map (x: x.place)) (
                  builtins.groupBy (x: x.target) (listed writtenPlace.${c.place} c.i)
                )
              ) copyOf;
              # Where each copy is written.
              writtenPlace = builtins.mapAttrs (_: c: cutPlaceOf c.i) copyOf;
              # The places an item stands at: its `own`, and `others`, that in every other copy of the name of `k`, the
              # copy that the item is or is written in; `at as s` keeps those of the copies `r` for which `as k r`. A
              # named value inside a copy is a copy itself, so no place is derived from another derived one.
              standing =
                item:
                let
                  k = copyOf.${prelude.last (chainOf item)};
                  own = placesOf item;
                  below =
                    builtins.substring (builtins.stringLength writtenPlace.${k.place}) (-1)
                      (builtins.head own).place;
                in
                {
                  inherit k own;
                  others = builtins.concatMap (
                    r:
                    if r.place == k.place then
                      [ ]
                    else
                      [
                        {
                          copy = r;
                          place = writtenPlace.${r.place} + below;
                          inherit (r.i) inst;
                          lists = lists.${r.place};
                        }
                      ]
                  ) candidates.${if rooted then k.i.k2 else k.i.id};
                };
              at = as: s: s.own ++ builtins.filter (p: as s.k p.copy) s.others;
              # Whether something is cut at one of those places. A place is looked up before a copy is compared.
              cutIn =
                as: s: cutAt s.own || builtins.any (p: stopped.${nodeName} ? ${p.place} && as s.k p.copy) s.others;
              # A copy that may stand for several says its places when asked.
              placed =
                item:
                if !cutHere then
                  item
                else
                  let
                    s = standing item;
                  in
                  if cutAt s.own || cutAt s.others then
                    item // { places = if cutIn countsFor s then at countsFor s else null; }
                  else
                    item;
            };
            droppedOf =
              cs:
              map (c: if again c then c.i // { repeats = true; } else c.i) (
                builtins.filter (c: fate.${c.place} != null && !(gone c.i)) cs
              );
            table = withParts (_: [ "" ] ++ reached) own brought;
            # Each question asks for the comparisons of the names it reads: `at key` is the item under a key or
            # null, `having` the items a predicate holds for, and `whole` every item, which asks for all.
            split =
              let
                copies = builtins.filter (c: apart ? ${c.i.k2}) named;
                inherit (copyPlaces)
                  body
                  chainOf
                  placed
                  ;
                nameOf = i: i.k2 or i.under or "";
                byPlace =
                  f:
                  builtins.listToAttrs (
                    map (c: {
                      name = c.place;
                      value = f c;
                    }) copies
                  );
                # ── WHAT IS KNOWN WITHOUT COMPARING BY CONTENT ──
                # What a copy includes, as far as it was read to place it: how many elements, the names of the named
                # ones, and the aspects others refer to. Copies of one instance that differ in this are different.
                # Not so where a value has a `type`: of a derivation `==` reads the output path alone.
                shape =
                  let
                    of =
                      elem: sites:
                      if elem ? type then
                        "type"
                      else if sites == [ ] then
                        null
                      else
                        prelude.imap0 (
                          i: site:
                          let
                            e = builtins.elemAt elem.includes i;
                          in
                          if site.kind == "content" && !(e ? __part) then
                            [
                              (if e ? type || !((site.info or { }) ? k2) then null else e.name or null)
                              (of e site.sites)
                            ]
                          # a function written here has a name by its place, so it says nothing
                          else if site.kind == "local" && facts.nodeData ? ${site.target} then
                            site.target
                          else
                            null
                        ) sites;
                  in
                  byPlace (c: of (contentOf c.i) (itemSites c.i));
                digests = byPlace (c: (sightingOf c.i).digest);
                # The copy in another instance that this one repeats, or itself.
                # An instance's copies stand together, so the search ends at the first of its own.
                like = byPlace (
                  c:
                  let
                    p = earlier (k: c: k.i.inst == c.i.inst || sameItem k.i c.i) candidates.${c.i.k2} c 0;
                  in
                  if p == null || copyOf.${p}.i.inst == c.i.inst then c.place else like.${p}
                );
                firstHere = builtins.listToAttrs (
                  map
                    (h: {
                      name = (builtins.head h).place;
                      value = null;
                    })
                    (
                      builtins.attrValues (
                        builtins.groupBy (
                          c:
                          builtins.toJSON [
                            c.i.k2
                            c.i.inst
                            shape.${c.place}
                          ]
                        ) copies
                      )
                    )
                );
                # Delivered whatever a comparison says, though its number may depend on one.
                stays =
                  place:
                  builtins.all (p: root p == p && (firstHere ? ${p} || !(apart ? ${copyOf.${p}.i.k2}))) (
                    chainOf copyOf.${place}.i
                  );

                # ── CUTS ──
                # The copy a place stands with as far as no comparison by content is made.
                root =
                  p:
                  if apart ? ${copyOf.${p}.i.k2} then
                    like.${p}
                  else if fate.${p} == null then
                    p
                  else
                    fate.${p};

                # ── A NAME'S TABLES ──
                # The instances of a name's parts in the order the node reaches them, reading those alone.
                rank = builtins.listToAttrs (
                  prelude.imap0 (value: name: { inherit name value; }) ([ "" ] ++ reached)
                );
                byRank =
                  insts:
                  builtins.sort (a: b: rank.${a} < rank.${b}) (
                    builtins.attrNames (builtins.intersectAttrs rank insts)
                  );
                names = builtins.mapAttrs (
                  k2: _:
                  let
                    g = candidates.${k2};
                    h = builtins.head g;
                    over =
                      ks:
                      let
                        own = builtins.listToAttrs (builtins.concatMap (c: map (i: entry (placed i)) (body c)) ks);
                      in
                      withParts byRank own (builtins.concatMap (broughtTo own) ks);
                    numbers = numbered (copyAtOf (idsOf g)) k2 (builtins.filter delivered g);
                  in
                  rec {
                    byDigest = builtins.groupBy (c: toString digests.${c.place}) g;
                    # The first copy written, where it stays: number 0 whatever the others are.
                    sure = stays h.place;
                    first = if sure then copy.${h.place} else { };
                    all = over numbers;
                    # Each copy as written, before it has a number.
                    copy = builtins.listToAttrs (
                      map (c: {
                        name = c.place;
                        value = over [ c ];
                      }) g
                    );
                    keys = builtins.listToAttrs (
                      map (c: {
                        name = c.place;
                        value = ik c.i;
                      }) numbers
                    );
                    # The copies a comparison decides.
                    open = if sure then builtins.tail g else g;
                    counts = builtins.listToAttrs (
                      builtins.genList (n: {
                        name = toString n;
                        value = null;
                      }) (builtins.length g)
                    );
                    openKeys = builtins.listToAttrs (builtins.concatMap (c: map entry (body c)) open);
                  }
                ) apart;

                # A key of a name ends its string at the last quote; the count and the path follow.
                heads = builtins.listToAttrs (
                  map (
                    k2:
                    let
                      t = builtins.toJSON [
                        "@"
                        k2
                      ];
                    in
                    {
                      name = builtins.substring 0 (builtins.stringLength t - 1) t;
                      value = names.${k2};
                    }
                  ) (builtins.attrNames names)
                );
                find =
                  k:
                  if table ? ${k} then
                    table.${k}
                  else
                    let
                      pieces = builtins.split "\"" k;
                      end = builtins.elemAt pieces (builtins.length pieces - 1);
                      head = builtins.substring 0 (builtins.stringLength k - builtins.stringLength end) k;
                      parts = builtins.split "[],]" end;
                      n = if builtins.length parts > 2 then builtins.elemAt parts 2 else "";
                      below = builtins.substring (1 + builtins.stringLength n) (builtins.stringLength end) end;
                      name = heads.${head};
                    in
                    if !(heads ? ${head}) then
                      null
                    else if name.sure && n == "0" then
                      name.first.${k} or null
                    # a number no copy could have, or a path none holds, is no key
                    else if name.counts ? ${n} && name.openKeys ? "${head},0${below}" then
                      name.all.${k} or null
                    else
                      null;

                # ── WHAT THE NODE REACHES ──
                closed =
                  visit: start:
                  builtins.listToAttrs (
                    map
                      (x: {
                        name = x.key;
                        value = null;
                      })
                      (
                        builtins.genericClosure {
                          startSet = builtins.concatMap visit start;
                          operator = x: builtins.concatMap visit (succ nodeName (reading.answered nodeName x.i));
                        }
                      )
                  );
                plain =
                  t:
                  let
                    key = keyOf alias t;
                  in
                  [
                    {
                      inherit key;
                      i = table.${key};
                    }
                  ];
                at = i: [
                  {
                    key = placeOf i;
                    inherit i;
                  }
                ];
                # A copy that stays is followed from its own place, as written (`bare`) or with the parts that its
                # repeats bring. One that a comparison decides is followed where `ask` names its place, as the copy
                # delivered for it.
                followed =
                  bare: ask:
                  closed
                    (
                      t:
                      let
                        place = prelude.last (chainOf t);
                        kept = if ask ? ${place} && fate.${place} != null then fate.${place} else place;
                        i = names.${nameOf t}.copy.${kept}.${ik (if t ? k2 then copyOf.${kept}.i else t)};
                      in
                      if !(names ? ${nameOf t}) then
                        plain t
                      else if t ? k2 && (if ask ? ${place} then gone t else !(stays place)) then
                        [ ]
                      else
                        at (
                          if bare then
                            t
                          else if ask ? ${place} then
                            i
                          else
                            i // { places = null; }
                        )
                    )
                    (
                      builtins.concatMap (
                        id: if reading.undecidedAt nodeName null id then [ ] else reach nodeName null id
                      ) (map (memberId nodeName) (nodes.${nodeName}.aspects or [ ]))
                    );
                staying = followed false { };
                asWritten = followed true { };
                # What a copy leads to, as written.
                below = byPlace (c: closed (t: if names ? ${nameOf t} then at t else plain t) [ c.i ]);
                mayDrop = holdsInstance nodeName (reading.answered nodeName) (
                  droppedOf joint ++ map (c: c.i) (builtins.concatMap (n: n.open) (builtins.attrValues names))
                );
                present =
                  k: item:
                  !mayDrop
                  || (
                    let
                      id = if names ? ${nameOf item} then placeOf item else k;
                      # The copies that lead to it, those with a digest first: they can be compared.
                      asked = builtins.partition (c: (c.i.digest or null) != null) (
                        builtins.filter (c: below.${c.place} ? ${id}) copies
                      );
                      all = asked.right ++ asked.wrong;
                      # Asked with a copy: what it is written in, and the copy it repeats, which leads on for it.
                      through =
                        cs:
                        followed false (
                          builtins.listToAttrs (
                            map (name: {
                              inherit name;
                              value = null;
                            }) (builtins.concatMap (c: chainOf c.i ++ builtins.filter (p: p != null) [ fate.${c.place} ]) cs)
                          )
                        )
                        ? ${id};
                    in
                    asWritten ? ${id}
                    || staying ? ${id}
                    || builtins.any (c: through [ c ]) all
                    || through all
                    # a part that a repeat brings hangs on a copy that does not lead to it as written
                    || through (builtins.concatMap (c: candidates.${c.i.k2}) all)
                    # what a repeat alone holds stays in `items` where no repeat holds an instance
                    || !(
                      holdsInstance nodeName (reading.answered nodeName) (droppedOf joint)
                      || holdsInstance nodeName (reading.answered nodeName) (droppedOf all)
                      || holdsInstance nodeName (reading.answered nodeName) (droppedOf named)
                    )
                  );
              in
              {
                whole = builtins.foldl' (a: n: a // n.all) table (builtins.attrValues names);
                alias = byPlace (
                  c:
                  let
                    name = names.${c.i.k2};
                    p = if fate.${c.place} == null then c.place else fate.${c.place};
                    h = builtins.head candidates.${c.i.k2};
                  in
                  if (name.sure && p == h.place) || gone c.i then ik h.i else name.keys.${p}
                );
                # Whether the copy at `p` repeats another, asked for `i`, which is written in it. A failure to compare
                # passes through with the name whose number waits for it.
                dropped =
                  p: i:
                  if !(apart ? ${copyOf.${p}.i.k2}) then
                    fate.${p} != null
                  else if stays p then
                    false
                  else
                    let
                      twin = (contentOf copyOf.${p}.i).name;
                    in
                    builtins.addErrorContext (
                      "gen-delivery: membershipGraph: node '${nodeName}': the number of a copy of '${(contentOf i).name}' depends "
                      + "on whether two copies of '${twin}' are one, and comparing those failed. Bind the value of '${twin}' "
                      + "once and include it twice, or give the two different names, or make what they hold readable."
                    ) (fate.${p} != null);
                # A digest is asked before what became of the earlier copy, and a shape before either.
                repeats =
                  k: c:
                  (
                    if k.i.inst != c.i.inst then
                      sameItem k.i c.i && fate.${k.place} == null
                    else
                      shape.${k.place} == shape.${c.place} && fate.${k.place} == null && sameItem k.i c.i
                  )
                  && !(gone k.i);
                alike = k: r: shape.${k.place} == shape.${r.place} && sameItem k.i r.i;
                # The copies that are the same in another instance, looked up by the digest before any content is compared.
                elsewhere =
                  k:
                  if digests.${k.place} == null then
                    [ ]
                  else
                    builtins.filter (
                      r: r.i.inst != k.i.inst && sameItem k.i r.i
                    ) names.${k.i.k2}.byDigest.${digests.${k.place}} or [ ];
                has = item: k: names ? ${nameOf item} || table ? ${k};
                at =
                  k:
                  let
                    item = find k;
                  in
                  if item != null && present k item then item else null;
                having =
                  holds:
                  prelude.filterAttrs present (
                    builtins.foldl' (
                      acc: k2:
                      let
                        name = names.${k2};
                        opened = c: builtins.filter holds (body c);
                        first = opened (builtins.head candidates.${k2});
                      in
                      acc
                      // (
                        if builtins.any (c: opened c != [ ]) name.open then
                          prelude.filterAttrs (_: holds) name.all
                        else if name.sure && first != [ ] then
                          builtins.intersectAttrs (builtins.listToAttrs (map entry first)) name.first
                        else
                          { }
                      )
                    ) (prelude.filterAttrs (_: holds) table) (builtins.attrNames names)
                  );
              };
          in
          if apart == { } then
            {
              dropped = droppedOf named;
              inherit (guardPlaces) answered;
              inherit alias table;
            }
          else
            {
              dropped = droppedOf named;
              inherit (guardPlaces) answered;
              inherit alias split;
              table = split.whole;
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
        if (item.copy or null) != null then
          builtins.seq id (builtins.seq copy { inherit id copy; })
        else
          id;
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
      #
      # Content the mint refuses has no digest, so `sameCopy` cannot say for two applied copies of it. It is
      # one class within its instance (gen-aspects `classing`), and `project` reads that class as the item's
      # id. Rooted, the id is the written position, so the class id is asked here, and only for such a pair.
      sameItem =
        a: b:
        (rooted || a.id == b.id)
        && (
          !(a ? sighting)
          || aspects.sameCopy (sightingOf a) (sightingOf b)
          || (
            rooted
            && a.inst != null
            && a.inst == b.inst
            && a.digest == null
            && b.digest == null
            && a.cid == b.cid
          )
        );
      sightingOf =
        item:
        let
          w = writtenAt item;
        in
        {
          elem = if item ? given then published.copiedElem w.anchor (contentOf item) else contentOf item;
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
              if c ? k2 then [ ] else [ (c // { has = hasInList (contentOf c); }) ] ++ unnamedBelow c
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
      # What a receiver's dropped copies hold, as items: M reaches it, and the copy each repeats delivers
      # its equal. Two equal copies can hold it under two ids (a guard, a value at another position). The
      # content written in a repeat of another instance's copy is held so too, but not its parts: they are
      # due, since the kept copy leads to them. What is held both ways is followed both ways. A site that the
      # order refuses leads nowhere where `read` says so: a delivered copy answers for it (`answered`, in `tableFor`).
      heldBy =
        nodeName: read: dropped:
        let
          holds =
            i:
            let
              # an instance's sites are read once
              leads = succ nodeName (read (i // { sites = itemSites i; }));
            in
            if i ? repeats then
              map (x: x // { repeats = true; }) (builtins.filter (x: x.inst == null || x.pos != [ ]) leads)
            else
              leads;
          at = map (i: {
            key = (if i ? repeats then "repeat " else "") + placeOf i;
            inherit i;
          });
        in
        map (x: x.i) (
          builtins.genericClosure {
            startSet = at (builtins.concatMap holds dropped);
            operator = x: at (holds x.i);
          }
        );
      # An instance that only a dropped copy holds is no item, nor is what it holds. No id is read for it.
      holdsInstance =
        nodeName: read: dropped:
        builtins.any (i: i.inst != null && i.pos == [ ]) (heldBy nodeName read dropped);
      # The parity door's first arm, over the vertices of S absent from O's answers. One that only a
      # dropped copy holds is excused, since the copy it repeats delivers its equal. What a member or a
      # delivered element holds is due, whatever a dropped copy also holds.
      undelivered =
        nodeName: inst: tabled: inQuery: elements: missing:
        let
          held = builtins.listToAttrs (
            map (i: {
              name = toString i.id;
              value = null;
            }) (heldBy nodeName tabled.answered tabled.dropped)
          );
          due = dueOf nodeName inst inQuery elements;
          extra = builtins.filter (v: !(held ? ${v}) || due ? ${v}) missing;
        in
        if extra != [ ] then throw (projectionParityRefusal nodeName (builtins.head extra) true) else null;
      # The ids a node's members and its delivered elements hold, as a set. It reads the classified sites
      # at the place each element's value is read (`contentOf`), never `succ`, `itemSites` or O's table:
      # it judges those, so a fault in one must not hide here too.
      dueOf =
        nodeName: inst: inQuery: elements:
        let
          reachIds =
            iid: id:
            if guardAt id then
              (if rooted then (x: x.at) else listed) {
                at =
                  (
                    if iid != null then
                      nestedOf nodeName iid
                    else if rooted then
                      rows.${nodeName}.reaches
                    else
                      instances.reaches.${nodeName} or null
                  ).${id} or [ ];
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
                else if s.kind != "content" then
                  [ ]
                else if s ? target then
                  # An applied body's content is in S by its address where its id is lazy (`reachedBy`). A row
                  # names no position, so there it is judged by the table.
                  (if rooted then [ ] else [ (if iid != null && inQuery ? ${a} then a else s.target) ])
                else
                  holds iid a s.sites
              ) sites
            );
          heldAt =
            item:
            let
              w = writtenAt item;
              under =
                live: sites:
                builtins.concatLists (
                  prelude.imap0 (
                    i: s:
                    let
                      inside = map (p: p // { place = "${p.place}/includes/${toString i}"; }) live;
                      on = builtins.filter (p: s.part or false || followedAt nodeName p s.target) live;
                    in
                    if s.kind == "local" then
                      builtins.concatMap (p: reachIds p.inst s.target) on
                    else if s.kind != "content" then
                      [ ]
                    else if s ? target then
                      let
                        a = (builtins.head inside).place;
                      in
                      (if rooted then [ ] else [ (if item.inst != null && inQuery ? ${a} then a else s.target) ])
                    else
                      under inside s.sites
                  ) sites
                );
            in
            if cutting && hasCuts nodeName then
              under (placesOf item) (
                builtins.foldl' (sites: i: (builtins.elemAt sites i).sites) (
                  if item.inst == null then
                    rootSitesOf item w.anchor
                  else if rooted then
                    rows.${nodeName}.sites.${item.inst}
                  else
                    sitesOfInstance item.inst
                ) w.pos
              )
            else
              holds item.inst (builtins.foldl' (a: i: "${a}/includes/${toString i}") w.anchor w.pos) (
                builtins.foldl' (sites: i: (builtins.elemAt sites i).sites) (
                  if item.inst == null then
                    rootSitesOf item w.anchor
                  else if rooted then
                    rows.${nodeName}.sites.${item.inst}
                  else
                    sitesOfInstance item.inst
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
        nodeName: S:
        let
          bodies =
            if nodeName == null then
              S.bodies
            else if rooted then
              rows.${nodeName}.supplied or { }
            else
              bodiesAt nodeName;
          names = builtins.attrNames (if nodeName == null then S.S else S);
          # The instances S holds, by declaration, include positions compared as numbers: as text `10`
          # sorts before `9`, so an unrelated include written earlier would change which copy is read
          # first. An applied body's content is no instance and is never sorted; each key is built once.
          instancesOf = builtins.sort before (
            builtins.concatMap (
              v:
              if
                !(facts.nodeData ? ${v}) && (if rooted then rows.${nodeName}.vertices ? ${v} else isVertex v)
              then
                [
                  {
                    inherit v;
                    at = builtins.toJSON [
                      ((if rooted then rows.${nodeName} else instances).instantiates.${v} or [ ])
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
        staticBase (if nodeName == null then S.S else S) names bodies
        ++ builtins.filter (e: rooted || e.value.id == null || S ? ${e.value.id}) (
          builtins.concatMap (
            x:
            if rooted then
              let
                item = rootedItem nodeName x.v;
              in
              map entry ([ item ] ++ contentTree item)
            else
              let
                item = instItem x.v;
              in
              map entry ([ item ] ++ contentTree (item // { inherit S; }))
          ) instancesOf
        );
      # The sites of the body that a static item stands in: those of an edited copy where it has one.
      rootSitesOf =
        item: anchor:
        item.givenSites or (if item ? given then item.sites else facts.includeSitesOf.${anchor});
      # The entries of the facts vertices S holds, in name order.
      # A class that the edit took away while the function written there stands in the list is refused where it is asked.
      takesAway =
        value@{
          includes ? [ ],
          ...
        }:
        includes != [ ]
        && builtins.any (
          e: builtins.isAttrs e && e ? writtenAtClassKey && !(value ? ${e.writtenAtClassKey})
        ) includes;
      takenAway =
        id: value:
        builtins.listToAttrs (
          map
            (e: {
              name = e.writtenAtClassKey;
              value = throw "gen-delivery: project: supplied aspect '${id}' takes class '${e.writtenAtClassKey}' away, and the function written there still stands in its includes list. Declare the changed aspect separately and include that declaration.";
            })
            (
              builtins.filter (
                e: builtins.isAttrs e && e ? writtenAtClassKey && !(value ? ${e.writtenAtClassKey})
              ) value.includes
            )
        );
      suppliedEntry =
        id: was: value:
        if takesAway value then
          suppliedKeys id was value // takenAway id value
        else
          suppliedKeys id was value;
      suppliedKeys =
        id: was: value:
        let
          checked =
            key: v:
            if builtins.isFunction v || (builtins.isAttrs v && v ? __functor) then
              throw "gen-delivery: project: supplied aspect '${id}' has a function at class '${key}'. Declare the changed aspect separately and include that declaration."
            else if aspects.isWrappedElem v then
              if v._type == "merge" then
                v // { contents = map (checked key) v.contents; }
              else
                v // { content = checked key v.content; }
            else
              v;
        in
        value
        // builtins.mapAttrs (
          key: v:
          if published.suppliedClass was value key v == null then
            # A property on a whole class ends at the copy, as it does in the class option of a declared aspect.
            if v ? _type then published.optionValue key (checked key v) else checked key v
          else
            throw "gen-delivery: project: supplied aspect '${id}' ${
              published.suppliedClass was value key v
            }. Declare the changed aspect separately and include that declaration."
        ) (builtins.intersectAttrs declaredSet value);
      staticBase =
        S: names: bodies:
        builtins.filter (e: rooted || e.value.id == null || S ? ${e.value.id}) (
          builtins.concatMap (
            v:
            if bodies ? ${v} then
              let
                item = nodeItem v // {
                  inherit (bodies.${v}) sites;
                  given = suppliedEntry v facts.nodeData.${v} bodies.${v}.given;
                };
              in
              if rooted then
                map (i: entry (i // { has = hasOf (contentOf i); })) ([ item ] ++ contentTree item)
              else
                # A copy's own list, edited or not, passes the same refusals as a declared one's (`entriesAt`).
                let
                  items = [ item ] ++ contentTree item;
                  refused = refusedIn items;
                in
                map (
                  i:
                  entry (
                    i
                    // {
                      has = builtins.seq refused (builtins.mapAttrs (_: builtins.seq refused) (hasOf (contentOf i)));
                    }
                  )
                ) items
            else if facts.nodeData ? ${v} then
              entriesAt.${v}
            else
              [ ]
          ) names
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
          split ? null,
          ...
        }@tabled:
        let
          keyIn =
            item:
            let
              k = keyOf alias item;
            in
            if (if split != null then split.has item k else table ? ${k}) then
              k
            else
              throw (projectionParityRefusal nodeName (if item.id != null then item.id else k) false);
        in
        {
          inherit
            table
            dropped
            keyIn
            split
            tabled
            ;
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
      reading = rec {
        undecidedAt =
          nodeName: inst: id:
          let
            edges =
              if inst == null then
                (if rooted then rows.${nodeName}.reaches else instances.reaches.${nodeName} or null)
              else
                nestedOf nodeName inst;
            declined =
              if rooted then
                (
                  if inst == null then
                    rows.${nodeName}.declined.reaches
                  else
                    rows.${nodeName}.declined.nestedAt.${inst} or [ ]
                )
              else if inst == null then
                instances.declined.reaches.${nodeName} or [ ]
              else
                instances.declined.nestedAt.${nodeName}.${inst} or [ ];
          in
          guardAt id
          && (if rooted then (edges.${id} or [ ]) == [ ] else listed { at = edges.${id} or null; } == [ ])
          && !(edges != null && builtins.isList declined && builtins.elem id declined);
        openAt =
          nodeName: item: s:
          s.kind == "local"
          && (
            if cutting && s.target != "" && hasCuts nodeName then
              builtins.any (p: undecidedAt nodeName p.inst s.target) (liveAt nodeName item s)
            else
              undecidedAt nodeName item.inst s.target
          );
        blind =
          s:
          s.kind != "local"
          && s.kind != "content"
          && !(s.kind == "element" && opts ? handledElements.${s.tag});
        # An item for `succ`, each site that the order refuses leading nowhere, so every other keeps its position
        # and its doors.
        answered =
          nodeName: item:
          let
            refused = s: blind s || openAt nodeName item s;
          in
          if !(builtins.any refused (itemSites item)) then
            item
          else
            item
            // {
              parts = (item.parts or { }) // {
                "" = [ ];
              };
              sites = map (
                s:
                if refused s then
                  {
                    kind = "local";
                    target = "";
                  }
                else
                  s
              ) (itemSites item);
            };
      };
      # A served second part leaves a content position behind. Only such holders can change the item domain.
      variableParts = builtins.mapAttrs (
        _: row:
        let
          parents =
            pos: elems: sites:
            builtins.concatLists (
              prelude.imap0 (
                i: site:
                let
                  e = builtins.elemAt elems i;
                in
                if site.kind == "sealed" && e ? __part then
                  [ pos ]
                else if site.kind == "content" then
                  parents (pos ++ [ i ]) (e.includes or [ ]) site.sites
                else
                  [ ]
              ) sites
            );
          positions = builtins.mapAttrs (
            id: _: parents [ ] (row.vertices.${id}.entry.includes or [ ]) row.sites.${id}
          ) row.openParts;
        in
        prelude.filterAttrs (_: ps: builtins.length ps > 1) positions
      ) rows;
      variableAt =
        n: item:
        item.inst != null
        && variableParts.${n} ? ${item.inst}
        && builtins.elem item.pos (builtins.tail variableParts.${n}.${item.inst});
      # The first depth-first part keeps its parent's row even when another receiver settles it.
      variableRow =
        n: item: variableAt n item && item.pos != builtins.head variableParts.${n}.${item.inst};
      # A node's undecided reaches over the published items: at its members (`roots`), and at each item
      # that holds one, the aspects it may lead to and the keys it does lead to. An item has a row too where
      # it holds a site the order refuses because no aspect of this tree can be named there (`blind`), and
      # the row says so (`opaque`). Either site is handed to `succ` as one that leads nowhere, so every
      # other keeps its position and its doors.
      undecidedOf =
        nodeName: rel: table:
        let
          # Only the evidence for an open holder needs the fleet's classification of its parts.
          evidenceSites =
            item:
            if rooted && item.inst != null && rows.${nodeName}.openParts ? ${item.inst} then
              builtins.foldl' (xs: i: (builtins.elemAt xs i).sites) (sitesOfInstance item.inst) item.pos
            else
              itemSites item;
          inherit (reading) answered blind;
          openAt = reading.openAt nodeName;
          held = item: s: blind s || openAt item s;
          members = map (memberId nodeName) (nodes.${nodeName}.aspects or [ ]);
          isOpen = reading.undecidedAt nodeName null;
          roots = {
            aspects = builtins.filter isOpen members;
            successors = map rel.keyIn (
              builtins.concatMap (id: if isOpen id then [ ] else reach nodeName null id) members
            );
          };
          opened =
            let
              holds =
                item:
                builtins.any (held item) (
                  if rooted && variableRow nodeName item then evidenceSites item else itemSites item
                );
            in
            if rel.split != null then rel.split.having holds else prelude.filterAttrs (_: holds) table;
          items = builtins.mapAttrs (k: item: {
            aspects = map (s: s.target) (builtins.filter (openAt item) (evidenceSites item));
            opaque = builtins.any blind (evidenceSites item);
            successors =
              if rooted && variableAt nodeName item then
                exact.${nodeName}.undecided.items.${k}.successors
              else
                map rel.keyIn (succ nodeName (answered nodeName item));
          }) opened;
          # A placed guard has no registry key. Retain the actual element until its evidence is read.
          targets =
            elems: sites:
            builtins.concatLists (
              prelude.imap0 (
                i: site:
                let
                  elem = builtins.elemAt elems i;
                in
                if site.kind == "local" then
                  [
                    {
                      key = site.target;
                      entry = elem;
                    }
                  ]
                else if site.kind == "content" && site ? target then
                  [
                    {
                      key = site.target;
                      entry = elem;
                      inherit (site) sites;
                    }
                  ]
                  ++ (if k2OfId site.target != null then targets (elem.includes or [ ]) site.sites else [ ])
                else if site.kind == "content" then
                  targets (elem.includes or [ ]) site.sites
                else
                  [ ]
              ) sites
            );
          pending =
            k:
            let
              item = opened.${k};
            in
            builtins.filter (x: builtins.elem x.key items.${k}.aspects) (
              targets ((contentOf item).includes or [ ]) (evidenceSites item)
            );
          next =
            x:
            let
              id = x.key;
              declared = facts.nodeData ? ${id};
              entry = if declared then facts.nodeData.${id} else x.entry;
              sites =
                if x ? sites then
                  x.sites
                else if declared then
                  facts.includeSitesOf.${id}
                else
                  aspects.includeSitesOfInstance cnf (values.aspects or { }) { vertices.${id}.entry = entry; } id;
              links =
                if k2OfId id != null && !(aspects.isGuardLeaf entry) then
                  [ ]
                else
                  targets (entry.includes or [ ]) sites;
            in
            {
              inherit id links sites;
            };
        in
        {
          inherit roots items;
          behind =
            if hasCutsBehind nodeName then
              behindUnder nodeName roots items opened evidenceSites
            else
              builtins.listToAttrs (
                map
                  (
                    x:
                    let
                      v = next x;
                    in
                    {
                      name = x.key;
                      value = {
                        aspects = map (r: r.key) v.links;
                        opaque = opaqueIn v.sites;
                      };
                    }
                  )
                  (
                    builtins.genericClosure {
                      startSet =
                        (map (key: { inherit key; }) roots.aspects)
                        ++ builtins.concatMap pending (builtins.attrNames items);
                      operator = x: (next x).links;
                    }
                  )
              );
        };
      # What a declaration includes, a guard's as if it fired: inline content opened (`localTargets`), and
      # whether an include in it is one that only a run, or another tree, could name.
      opaqueIn = builtins.any (
        s:
        if s.kind == "content" then
          opaqueIn s.sites
        else
          s.kind != "local" && !(s.kind == "element" && opts ? handledElements.${s.tag})
      );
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
      # The entry an item delivers: a node's value or an instance's entry, or the element at the
      # site's position inside its anchor's `includes`, descending through each level's `includes`.
      contentOf =
        item:
        if item ? given then
          # What stands in the list of a copy can be edited too, and is read as the copy itself is.
          if item.pos == [ ] then
            item.given
          else
            let
              w = writtenAt item;
              elem = builtins.foldl' (e: i: builtins.elemAt e.includes i) item.given w.pos;
            in
            suppliedEntry w.anchor (published.writtenElem w.anchor elem) elem
        else
          let
            w = writtenAt item;
          in
          builtins.foldl' (e: i: builtins.elemAt e.includes i) (
            if item.inst != null then
              (if rooted then rows.${item.sourceNode} else instances).vertices.${item.inst}.entry
            else
              facts.nodeData.${w.anchor}
          ) w.pos;
      # The entry as the node delivers it, for its classes and its graphs alike, but that a class priority is ranked in
      # the classes alone (`ranked`). Where another definition of the same
      # aspect, in an instance of its own, outranks a class value here (gen-aspects `outranked`), that class is an
      # empty module, so the lists stay positional. A value's WHNF asks nothing. Null where nothing is outranked.
      entryOf =
        nodeName:
        let
          lost = (if rooted then rows.${nodeName} else instances).outranked or { };
          gone = if rooted then lost else lost.${nodeName} or { };
        in
        if gone == { } then
          null
        else
          item: entry:
          if item.inst == null || item.pos != [ ] then
            entry
          else
            entry
            // builtins.mapAttrs (
              a: v:
              let
                isLost = gone.${a} ? ${item.inst};
              in
              if builtins.isAttrs v && builtins.attrNames v == [ "imports" ] then
                v // { imports = if isLost then [ ] else v.imports; }
              else if isLost then
                { imports = [ ]; }
              else
                v
            ) (builtins.intersectAttrs gone entry);
      # ── EACH LIST'S LENGTH IS DECIDED FROM SHARED FACTS; THE ORDER STAYS PER NODE ──
      # A node's key set is the declaration's, and each list's length is its element SET's, never
      # its ORDER's. M distributes over the first step: `members (includes | nested)*` from a
      # receiver is the union, over its members, of `includes*` from each member (a facts vertex has
      # no `nested` edge), so a static reach is one resolution PER FACTS VERTEX, shared by every
      # receiver, and a node's projection is the union of its members' reaches. A reach's facts (its
      # set, O's table over it and the table's count per declared class) are shared per MEMBER SET
      # by every node with that set (`staticAt` for one member, `staticByList` of the first list that has the set for several). A count
      # reads each delivered item's decision for its one class only after its vertex's sites pass
      # `succ`'s own refusals, so a reach that O would refuse refuses here first. A node whose reach meets a
      # guard leaf, or that the instance relation lists, takes the per-node strata whole: its
      # instances live at its own scope.
      # The static stratum's own graph: the facts vertices and their `includes` edges, the shared
      # lift without its receivers and instances, so a static reach reads neither and its vertex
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
        v: _: refusedIn ([ (nodeItem v) ] ++ staticTree.${v})
      ) facts.nodeData;
      refusedIn = builtins.foldl' (
        acc: item:
        let
          sites = itemSites item;
        in
        builtins.foldl' (
          acc': i:
          let
            site = builtins.elemAt sites i;
          in
          if site.kind != "local" && site.kind != "content" then
            siteRefusal item i site
          # beside a declared cut key a visible edit is refused, whichever class is asked (`succAt`)
          else if !rooted && site ? edited then
            builtins.seq site.edited acc'
          else
            acc'
        ) acc (builtins.genList (i: i) (builtins.length sites))
      ) null;
      setOf =
        vs:
        builtins.listToAttrs (
          map (v: {
            name = v;
            value = false;
          }) vs
        );
      # A static reach's facts: its set, O's table over it (the one table both O and the counts read),
      # and the table's count per declared class. Null when S meets a guard leaf: its instances live
      # at the reaching node's own scope.
      staticFacts = start: factsOver (closeOver null start);
      factsOver =
        closure:
        let
          inherit (closure) S bodies;
          names = builtins.filter (v: facts.nodeData ? ${v}) (builtins.attrNames S);
        in
        if cutKeys != [ ] && builtins.seq (answeredAt null S) false then
          null
        else if builtins.any (v: aspects.isGuardLeaf facts.nodeData.${v}) names then
          null
        else if builtins.any (v: inClass.${v}) names then
          let
            # No node is named: S holds no guard leaf here, so no copy sits in an instance and none is read.
            inherit (tableFor null { inherit S bodies; })
              table
              alias
              dropped
              answered
              ;
          in
          {
            inherit
              S
              table
              alias
              dropped
              answered
              ;
            countOf = countOfIn table;
          }
        else
          # THE PLAIN REACH. S holds the node of every named copy it reaches, so a set with none has
          # nothing to compare, order or drop, and pays for none of it.
          let
            table = builtins.listToAttrs (staticBase S names bodies);
          in
          {
            inherit S table;
            alias = noAlias;
            dropped = noDropped;
            countOf = countOfIn table;
          };
      # A table's count per declared class: each a thunk, asking every delivered item about that one
      # class alone through its shared decision, so counting nixos decides no item's home.
      countOfIn =
        table:
        let
          items = builtins.attrValues table;
        in
        builtins.mapAttrs (
          a: _: builtins.length (builtins.filter (i: (i.has).${a} or false) items)
        ) declaredSet;
      # One member's reach, shared by every node whose member list is that one vertex.
      staticAt = builtins.mapAttrs (v: _: staticFacts [ v ]) facts.nodeData;
      # A member set's key: its member vertex ids, sorted and deduplicated (`setOf`'s names), since
      # `S` depends on neither the order nor the repetition of the members, unless an edited copy and another value of its
      # aspect are both in reach (`ordered`). A key is graph identity only: no user value is forced or rendered to make it.
      setKeyOf = ids: builtins.toJSON (builtins.attrNames (setOf ids));
      # Whether a declaration leads to an include by value: its own preorder, up to the first. It reads the lists that a walk
      # of any node reads before it meets a copy, and no other, so a node that asks its members in its own order opens nothing
      # that its walk would leave shut. One fact per declaration, for every node.
      bears = builtins.mapAttrs (
        v: _:
        builtins.any (i: i ? stop) (
          published.preorder
            {
              ends = x: !(leads ? ${x.key}) || (leads.${x.key}.kids or null) == [ ];
              below =
                x: _: up:
                if leads.${x.key} ? kids then
                  {
                    inherit (leads.${x.key}) kids;
                    inherit up;
                  }
                else
                  leads.${x.key};
            }
            [
              {
                kids = [ { key = v; } ];
              }
            ]
        )
      ) facts.nodeData;
      leads =
        let
          byValue = s: if s.kind == "content" then builtins.any byValue s.sites else s ? given;
          targets = builtins.concatMap (
            s:
            if s.kind == "local" then
              [ { key = s.target; } ]
            else if s.kind == "content" then
              targets s.sites
            else
              [ ]
          );
        in
        builtins.mapAttrs (
          v: _:
          if guardAt v then
            null
          else if builtins.any byValue facts.includeSitesOf.${v} then
            { stop = true; }
          else
            {
              kids = targets facts.includeSitesOf.${v};
            }
        ) facts.nodeData;
      # One member list's own walk, and the facts over it where its order decides which body an aspect has. Only a walk in
      # the order that the host wrote can tell: in another one a copy would be met that this host never follows.
      staticByList = listsOf (ids: rec {
        closure = closeOver null ids;
        facts = factsOver closure;
      });
      listsOf =
        make:
        builtins.listToAttrs (
          builtins.concatMap (
            nodeName:
            if setKeyAt.${nodeName} == null then
              [ ]
            else
              let
                ids = idsAt nodeName;
              in
              [
                {
                  name = builtins.toJSON ids;
                  value = make ids;
                }
              ]
          ) (builtins.attrNames nodes)
        );
      idsAt = nodeName: map (k: facts.nodeIdOf.${k}) (nodes.${nodeName}.aspects or [ ]);
      # Each selected node's member-set key, made once per node and read both by the memo's domain and
      # by the node's own lookup. Null where the node takes no several-member entry:
      # it is on the per-node strata, it has one member, or a member does not resolve, which then
      # refuses through `memberId` on that node's own read, never on another's.
      setKeyAt = builtins.mapAttrs (
        nodeName: inst:
        let
          ks = inst.aspects or [ ];
        in
        if
          instances.reaches ? ${nodeName}
          || instances.nestedAt ? ${nodeName}
          || builtins.length ks == 1
          || !(builtins.all (k: builtins.isString k && facts.nodeIdOf ? ${k}) ks)
        then
          null
        else
          setKeyOf (map (k: facts.nodeIdOf.${k}) ks)
      ) nodes;
      # Several members' reach is shared by every node whose member list has that one set: the first list that
      # has it, whose facts they take. Its domain is the selected nodes' member lists, read declaration-side.
      staticBySet = builtins.listToAttrs (
        builtins.concatMap (
          nodeName:
          if setKeyAt.${nodeName} == null then
            [ ]
          else
            [
              {
                name = setKeyAt.${nodeName};
                value = builtins.toJSON (idsAt nodeName);
              }
            ]
        ) (builtins.attrNames nodes)
      );
      sharedReach =
        nodeName: inst:
        if instances.reaches ? ${nodeName} || instances.nestedAt ? ${nodeName} then
          null
        else if setKeyAt.${nodeName} != null then
          let
            first = staticBySet.${setKeyAt.${nodeName}};
            own = builtins.toJSON (idsAt nodeName);
          in
          if
            own != first && builtins.any (v: bears.${v}) (idsAt nodeName) && staticByList.${own}.closure.ordered
          then
            staticByList.${own}.facts
          else
            staticByList.${first}.facts
        else
          let
            ids = map (memberId nodeName) (inst.aspects or [ ]);
          in
          if builtins.length ids == 1 then
            staticAt.${builtins.head ids}
          else
            staticByList.${staticBySet.${setKeyOf ids}}.facts;
      # A PRIORITY ON A WHOLE CLASS RANKS THE INSTANCES OF ONE DEFINITION AT THIS NODE, and ends there (ADR-0029): a
      # function of the user has one for each, and the strongest of them stands. The instances that it outranks
      # deliver an empty module, as `entryOf` does, so the lists stay positional. Asked of class `a` where an
      # element says a priority for it, and of that element's aspect alone.
      ranked =
        nodeName: elements: reached: a:
        let
          relation = if rooted then rows.${nodeName} else instances;
          own = i: (builtins.elemAt reached i).has.${a} or false;
          instanceAt = i: (builtins.elemAt elements i).inst;
          rankAt = i: if own i == true then 100 else (own i).priority;
          content = builtins.filter (i: own i != false) (builtins.genList (i: i) (builtins.length reached));
          aspectOf = id: builtins.head relation.instantiates.${id};
          byAspect = builtins.groupBy (i: aspectOf (instanceAt i)) (
            builtins.filter (i: instanceAt i != null && (builtins.elemAt elements i).pos == [ ]) content
          );
          # The aspects with a function in a list of an instance here. It is a definition of its own under the same
          # aspect, so there each instance is asked which definition it is of.
          parted =
            let
              nestedAt = if rooted then relation.nestedAt else relation.nestedAt.${nodeName} or { };
            in
            builtins.groupBy aspectOf (
              builtins.filter (id: nestedAt.${id} ? ${aspectOf id}) (builtins.attrNames nestedAt)
            );
          # Those of one aspect's instances that a stronger one of the same definition outranks.
          lostAmong =
            aspect: is:
            if builtins.tail is == [ ] || builtins.all (i: rankAt i == rankAt (builtins.head is)) is then
              [ ]
            else if parted ? ${aspect} then
              let
                x = builtins.head (builtins.filter (i: own i != true) is);
                made = builtins.partition (
                  i:
                  i == x
                  || (own x).madeBy == null
                  || (own x).madeBy (instanceAt i) relation.vertices.${instanceAt i}.formals
                ) is;
              in
              weaker made.right
              ++ (if builtins.any (i: own i != true) made.wrong then lostAmong aspect made.wrong else [ ])
            else
              weaker is;
          weaker =
            is:
            let
              best = builtins.foldl' (
                p: i: if p == null || rankAt i != null && rankAt i < p then rankAt i else p
              ) null is;
            in
            builtins.filter (i: rankAt i != null && rankAt i > best) is;
          lost = builtins.groupBy toString (
            builtins.concatLists (builtins.attrValues (builtins.mapAttrs lostAmong byAspect))
          );
          withValue =
            r: v:
            r
            // {
              entry = r.entry // {
                ${a} = v;
              };
            };
        in
        map (
          i:
          if lost ? ${toString i} then
            withValue (builtins.elemAt reached i) { imports = [ ]; }
          else if own i == true then
            builtins.elemAt reached i
          else
            withValue (builtins.elemAt reached i) (own i).module
        ) (builtins.filter (i: own i == true || lost ? ${toString i} || (own i).module != null) content);
      # Where the class value of an applied element was written, in the words of the mint's own label: the aspect of its
      # instance, and the place in that one's body, or the name of named content.
      placeOfClass =
        nodeName: r: a:
        let
          aspect = builtins.head (if rooted then rows.${nodeName} else instances).instantiates.${r.oid};
          meta = facts.nodeData.${aspect}.meta or { };
          place =
            if r.entry ? name then
              ".includes.${r.entry.name}"
            else if r.eid == r.oid then
              ""
            else
              builtins.replaceStrings [ "/" ] [ "." ] (prelude.removePrefix r.oid (r.eid.id or r.eid));
        in
        "${meta.file or "<unknown-file>"}, via option ${
          builtins.concatStringsSep "." (meta.loc or [ aspect ])
        }${place}.${a}";
      # O's half of a node: its element list over M's projection and the positional projections of it
      # (classes; element and instance ids). It reads the node's static facts in place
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
          tabled =
            if rooted then
              relsOf.${nodeName}.tabled
            else if sharedOf.${nodeName} == null then
              tableFor nodeName inQuery
            else
              sharedOf.${nodeName};
          inOrder = builtins.listToAttrs (
            map (i: {
              name = i.id;
              value = null;
            }) (builtins.filter (i: i.id != null) elements)
          );
          delivers =
            v:
            (if rooted then rows.${nodeName}.vertices ? ${v} else instances.vertices ? ${v})
            || inQuery.${v}
            || (facts.nodeData ? ${v} && !(aspects.isGuardLeaf facts.nodeData.${v}));
          # THE PROJECTION-PARITY DOOR, folded into O. Its second arm fires at O's edges (`keyIn`); its
          # first here, where a delivered vertex of S is absent from O's answers. Guards and inline
          # positions that are no node are not delivered vertices, so neither side counts them; an
          # anonymous declaration is one, so both do.
          _parity =
            let
              missing =
                builtins.filter (v: delivers v && !(inOrder ? ${v})) (builtins.attrNames inQuery)
                ++ (
                  if rooted then
                    builtins.concatMap (
                      i: if i.pos == [ ] || i.id == null || inOrder ? ${i.id} then [ ] else [ i.id ]
                    ) (builtins.attrValues tabled.table)
                  else
                    [ ]
                );
            in
            if missing != [ ] then undelivered nodeName inst tabled inQuery elements missing else null;
          entryAt = entryOf nodeName;
          reached = builtins.seq _parity (
            map (
              item:
              let
                entry = contentOf item;
              in
              {
                entry = if entryAt == null then entry else entryAt item entry;
                # The item's shared content decisions where it is a table's record; a record built
                # here (an instance's) decides its own, once.
                has = item.has or (if item.pos == [ ] then hasOf entry else hasInList entry);
                eid = eidOf item;
                # The contributing instance: inline content belongs to its host's instance.
                oid = if rooted && item.inst == null && item ? k2 then item.cid else item.host or item.id;
              }
            ) elements
          );
          # Per delivery class: its one authored class with content here (or none) and the reached
          # elements carrying it, in closure order, built only where a list is read. `classes`,
          # `elementIds` and `instanceIds` are three positional projections of this list, so their
          # positions agree by construction. Whether an authored class has content here is read off the member
          # set's shared counts on the static path, so no element is asked; on the per-node strata, off the
          # elements' own decisions for that class alone, in one pass.
          delivered = builtins.mapAttrs (
            dc: as:
            if sharedOf.${nodeName} != null then
              let
                w = oneAuthored nodeName dc (builtins.filter (a: sharedOf.${nodeName}.countOf.${a} > 0) as);
                a = builtins.head w;
              in
              {
                inherit a;
                elements = if w == [ ] then [ ] else builtins.filter (r: (r.has).${a} or false) reached;
              }
            else
              let
                held = builtins.concatMap (
                  a:
                  if builtins.any (r: (r.has).${a} or false != false) reached then
                    let
                      by = builtins.groupBy (
                        r:
                        if (r.has).${a} or false == true then
                          "content"
                        else if (r.has).${a} or false == false then
                          "none"
                        else
                          "ranks"
                      ) reached;
                      held = if by ? ranks then ranked nodeName elements reached a else by.content;
                    in
                    if held == [ ] then
                      [ ]
                    else
                      [
                        {
                          inherit a;
                          elements = held;
                        }
                      ]
                  else
                    [ ]
                ) as;
              in
              if held == [ ] then
                nothing
              else
                builtins.head (
                  if builtins.tail held == [ ] then held else oneAuthored nodeName dc (map (d: d.a) held)
                )
          ) (authoredBy nodeName);
        in
        {
          # No module system need take a `mkMerge` for a module, so an applied one is handed on as its parts.
          classes = builtins.mapAttrs (
            _: d:
            map (
              r:
              if r.entry.${d.a} ? _type && (r.entry.${d.a}._type != "if" || r.entry.${d.a}.content ? _type) then
                aspects.classModuleAt (placeOfClass nodeName r d.a) r.entry.${d.a}
              else
                r.entry.${d.a}
            ) d.elements
          ) delivered;
          # The two identity projections share one attribute, so a read of neither (`realize`'s)
          # allocates no thunk for the second.
          ids = {
            elementIds = builtins.mapAttrs (_: d: map (r: r.eid) d.elements) delivered;
            instanceIds = builtins.mapAttrs (_: d: map (r: r.oid) d.elements) delivered;
          };
        };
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
      # Every declared delivery class is a key; one with no content here is `[ ]`, decided off the
      # member set's shared counts alone. Two authored classes with content in one delivery class
      # refuse where that class is read.
      sharedClassesOf =
        nodeName: shared:
        # With no entry each declared class is its own delivery class, so no two collide, and each
        # list reads its count alone.
        if !(opts ? deliveryClasses.${nodeName}) then
          builtins.mapAttrs (dc: n: if n == 0 then [ ] else sized nodeName dc n) shared.countOf
        else
          builtins.mapAttrs (
            dc: as:
            if builtins.filter (a: shared.countOf.${a} > 0) as == [ ] then
              [ ]
            else
              sized nodeName dc
                shared.countOf.${
                  builtins.head (oneAuthored nodeName dc (builtins.filter (a: shared.countOf.${a} > 0) as))
                }
          ) (authoredBy nodeName);
      # A copy may repeat what its original's list holds, or hold what another aspect's list does, and each is one declaration.
      # So where a name comes twice, one that stands in a copy counts as often as the copy's original has it, and one that
      # the original has not counts where it was written, or once.
      placedNamesOf = builtins.mapAttrs (
        n: _:
        let
          bodies = if rooted then rows.${n}.supplied or { } else bodiesAt n;
        in
        if bodies == { } then
          builtins.concatMap (v: placedIn.${v} or [ ]) (builtins.attrNames reachedByOf.${n})
        else
          placedBeside bodies (builtins.attrNames reachedByOf.${n})
      ) nodes;
      placedBeside =
        bodies: reached:
        let
          listed = builtins.concatMap (
            v: if bodies ? ${v} then placedOf bodies.${v}.sites else placedIn.${v} or [ ]
          ) reached;
          copied = builtins.attrNames (
            builtins.groupBy (id: id) (
              builtins.concatMap (v: if bodies ? ${v} then placedOf bodies.${v}.sites else [ ]) reached
            )
          );
          own = builtins.concatMap (
            v:
            if bodies ? ${v} then
              builtins.filter (id: builtins.elem id copied) (placedIn.${v} or [ ])
            else
              placedIn.${v} or [ ]
          ) reached;
        in
        if distinct listed || copied == [ ] then
          listed
        else
          own ++ builtins.filter (id: !(builtins.elem id own)) copied;
      distinct =
        ids: builtins.length ids == builtins.length (builtins.attrNames (builtins.groupBy (id: id) ids));
      settled = builtins.mapAttrs (_: ids: ids == [ ] || distinct ids) placedNamesOf;
      checkPlacedName =
        n: id:
        if builtins.length (builtins.filter (x: x == id) placedNamesOf.${n}) > 1 then
          builtins.seq (published.parentOf.${id} or null) null
        else
          null;
      checkPlaced =
        n:
        if settled.${n} then
          null
        else
          let
            grouped = builtins.groupBy (id: id) placedNamesOf.${n};
            repeated = builtins.removeAttrs grouped (
              builtins.filter (id: builtins.length grouped.${id} == 1) (builtins.attrNames grouped)
            );
          in
          builtins.deepSeq (builtins.intersectAttrs repeated published.parentOf) null;
      # Per node, shared by its entry and by `instanceIds`.
      sharedOf = builtins.mapAttrs (if rooted then (_: _: null) else sharedReach) nodes;
      ordersOf = builtins.mapAttrs orderOf nodes;
      # Per node, the one relation its order and its `contentGraph` read, over its O table.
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
      inherit settled;
      nodes = builtins.mapAttrs (nodeName: inst: {
        bindings = {
          node = if cutting then handed.${nodeName} else inst;
        };
        classes =
          if sharedOf.${nodeName} == null then
            ordersOf.${nodeName}.classes
          else
            sharedClassesOf nodeName sharedOf.${nodeName};
        elementIds = ordersOf.${nodeName}.ids.elementIds;
      }) nodes;
      # `{ <node> = { <delivery class> = [ <instance id> ]; }; }`: each element's CONTRIBUTING
      # INSTANCE, positional beside `elementIds`. Inline content belongs to its host,
      # so an anonymous declaration's or an applied body's `<iid>/includes/<i>` is never one. Held at
      # the projection's top level, so a node entry allocates nothing for it.
      instanceIds = builtins.mapAttrs (nodeName: _: ordersOf.${nodeName}.ids.instanceIds) nodes;
      # `{ <node> = { roots = [ itemKey ]; items.<itemKey> = { successors; eid; oid; entry; }; undecided; }; }`:
      # the node's delivery relation, the graph both orders walk. Its domain is the node's O table:
      # every reachable item, contentless and target-less positions and applied-body content
      # included, the synthetic order root excluded. Roots are the member reaches in authored order,
      # each in the relation's instance order; successors are `succ`'s, in authored include
      # position, repetitions kept. An item key is opaque: a traversal key, never an id. Lazy per
      # node, item and field: reading roots or successors forces no entry. `undecided` names what the items
      # cannot show (`undecidedOf`), beside them and never in them; no read of the others forces it.
      contentGraph = builtins.mapAttrs (
        nodeName: _:
        let
          rel = relsOf.${nodeName};
          entryAt = entryOf nodeName;
          table =
            if rel.dropped != [ ] && holdsInstance nodeName rel.tabled.answered rel.dropped then
              builtins.intersectAttrs (reachedIn rel) rel.table
            else
              rel.table;
          known = builtins.mapAttrs (k: item: {
            successors = if byPlace nodeName item then map rel.keyIn (shown nodeName item) else rel.succOf.${k};
            # `orderOf`'s `reached` attribution, item for item.
            eid = eidOf item;
            oid = if rooted && item.inst == null && item ? k2 then item.cid else item.host or item.id;
            entry = if entryAt == null then contentOf item else entryAt item (contentOf item);
          }) table;
        in
        if rooted then
          let
            graphItems = if variableParts.${nodeName} != { } then exact.${nodeName}.items else known;
          in
          rec {
            roots = rel.startKeys;
            items = builtins.seq (checkPlaced nodeName) graphItems;
            # `occurrenceAt <key>`: `{ item; successors; }`, or `null` where the node has no such occurrence
            # (lib/occurrence.nix).
            occurrenceAt = import ./occurrence.nix {
              inherit
                prelude
                nodeName
                itemAt
                roots
                itemSites
                contentItem
                placeIn
                nodeItem
                ;
              inherit (rel) keyIn;
              items = if rel.split != null then { } else table;
              row = rows.${nodeName};
              itemOf = k: if rel.split != null then rel.split.at k else table.${k} or null;
              reach = reach nodeName;
              instanceItem = rootedItem nodeName;
            };
            itemAt =
              k:
              if rel.split != null then
                let
                  item = rel.split.at k;
                in
                if item == null then
                  (if variableParts.${nodeName} != { } then items.${k} or null else null)
                else
                  {
                    successors =
                      if variableAt nodeName item then items.${k}.successors else map rel.keyIn (shown nodeName item);
                    eid = eidOf item;
                    oid = if item.inst == null && item ? k2 then item.cid else item.host or item.id;
                    entry = if entryAt == null then contentOf item else entryAt item (contentOf item);
                  }
              else if !(known ? ${k}) then
                items.${k} or null
              else if variableAt nodeName table.${k} then
                known.${k} // { successors = items.${k}.successors; }
              else
                known.${k};
            undecided = undecidedOf nodeName rel table;
          }
        else
          {
            roots = rel.startKeys;
            items = known;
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
          "handledElements"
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
      declaration =
        if !(o ? handledElements) then
          requireCnf cnf
        else
          let
            declared = requireCnf cnf;
            handlers = o.handledElements;
            make = if aspects ? mkIncludeElement then aspects.mkIncludeElement declared else null;
            check =
              tag:
              let
                # Force the configuration door before catching tag and handler failures.
                valid =
                  if make == null then
                    { success = false; }
                  else
                    builtins.tryEval (builtins.seq (make tag null) true && handlers.${tag} == true);
              in
              if valid.success && valid.value then
                true
              else
                throw "gen-delivery: project: handledElements.${tag} must name a declared include element and be true";
            shape = builtins.tryEval (builtins.isAttrs handlers);
          in
          builtins.seq declared (
            if shape.success && shape.value then
              builtins.seq (builtins.all check (builtins.attrNames handlers)) declared
            else
              throw "gen-delivery: project: handledElements must be an attrset"
          );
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
      # passing none meets the no-instance door at every parametric reach. Check the relation's fields here.
      # Opening its fleet maps would make a rooted question validate every peer.
      # The empty relation's `containment` and `innermost` are `null`, never
      # `{ }`: an empty forest would read every subtree route as open (den-hoag-esbvg P3), and `forward`
      # refuses a subtree route over `null` by name.
      instances =
        let
          v = o.instances;
        in
        if !(o ? instances) then
          {
            byNode = { };
            vertices = { };
            instantiates = { };
            reaches = { };
            nestedAt = { };
            declined = {
              reaches = { };
              nestedAt = { };
            };
            containment = null;
            innermost = null;
            cut = null;
          }
        else if
          builtins.isAttrs v
          &&
            # `outranked` and `undecided` may be absent: a relation made by hand need not say them
            builtins.attrNames (
              removeAttrs v [
                "outranked"
                "undecided"
              ]
            ) == [
              "byNode"
              "containment"
              "cut"
              "declined"
              "innermost"
              "instantiates"
              "nestedAt"
              "reaches"
              "vertices"
            ]
          && builtins.isAttrs v.byNode
          && builtins.isAttrs v.containment
          && builtins.isAttrs v.innermost
          && (v.cut == null || builtins.isAttrs v.cut)
        then
          v
        else
          throw instancesShapeRefusal;
      full =
        if
          !(o ? instances)
          || (
            builtins.all builtins.isAttrs (builtins.attrValues (removeAttrs instances [ "cut" ]))
            &&
              builtins.attrNames instances.declined == [
                "nestedAt"
                "reaches"
              ]
            && builtins.all builtins.isAttrs (builtins.attrValues instances.declined)
          )
        then
          projectNodes false null declaration facts o instances order nodes values
        else
          throw instancesShapeRefusal;
      receivers = projectNodes true full.contentGraph declaration facts o instances order nodes values;
      # A receiver whose row the relation states.
      settled = n: instances.byNode ? ${n} && receivers.settled.${n};
      # One facts record per `project` call, shared by the flat registry and the node projection: each
      # node's sites are a thunk in it, resolved at most once however many nodes reach that node.
      facts = aspects.projectionFacts (
        declaration // { __suppliedSites = if instances.cut != null then "cuts" else true; }
      ) (values.aspects or { });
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
          builtins.seq instances (
            {
              # The FLAT aspect registry (keyed by aspect path): each entry carries its per-class
              # deferredModule fields. The deferredModules are inspectable but unforced, so class bodies
              # cross into a target's evaluation unevaluated. Absent an `aspects` surface, this is empty.
              aspects = registry;

              membershipGraph = receivers.contentGraph;
              # The entity graph, carried from the relation (one hand-off, den-hoag-esbvg §2.4): the one-step
              # `containment` and the `innermost` view, read by `forward`'s subtree routes; `null` without
              # `instances`.
              inherit (instances) containment innermost;
            }
            // (
              # The per-node build projection — a node-keyed reshape of the flat registry, driven by each
              # node's `aspects` membership. This is what the terminal builds from. Beside it, each
              # element's contributing instance (`instanceIds`), the attribution `forward` reads.
              # Enumeration and class delivery share the same table.
              if !(o ? instances) then
                { inherit (full) nodes instanceIds contentGraph; }
              else
                {
                  contentGraph = builtins.mapAttrs (
                    n: _:
                    if settled n then
                      {
                        inherit (receivers.contentGraph.${n}) roots items undecided;
                      }
                    else
                      full.contentGraph.${n}
                  ) nodes;
                  nodes = builtins.mapAttrs (n: _: {
                    inherit (receivers.nodes.${n}) bindings;
                    inherit (if settled n then receivers.nodes.${n} else full.nodes.${n}) classes elementIds;
                  }) nodes;
                  instanceIds = builtins.mapAttrs (
                    n: _: if settled n then receivers.instanceIds.${n} else full.instanceIds.${n}
                  ) nodes;
                }
            )
          )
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
