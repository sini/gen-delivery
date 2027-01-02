# gen-delivery

The **delivery-class realization surface**: the projection that discovers which aspect keys are
declared delivery classes and reshapes the flat aspect registry per node, and the fold that hands
each class's collected content to its target-owned terminal.

```nix
genDelivery = inputs.gen-delivery.lib {
  algebra = inputs.gen-algebra.lib;
  aspects = inputs.gen-aspects.lib;
  graph = inputs.gen-graph.lib;
  identity = inputs.gen-identity.lib;
  prelude = inputs.gen-prelude.lib;
  scope = inputs.gen-scope.lib;
};

# options first, then the mkAspectSchema argument you built your grammar from, then your own
# resolved config, the subject
projected = genDelivery.project {
  selectNodes = v: v.hosts;   # which attrset of your values holds the node instances
} myAspectSchemaArgs composed.values;

# options first, then the terminals, then the projection, the subject
realized = genDelivery.realize { } {
  nixos = carriage: mySystemBuilder carriage;
} projected;
# => { nixos = { <node> = <artifact>; }; }
```

Projection leaves the registry-wide dead-nested lint to explicit inspection. Force `aspects.graphFacts cnf values.aspects` to request its warnings, including failure under `abort-on-warn`. Projection still reads class definitions on reached nodes.

## Why it exists

A **delivery class** is content declared on an aspect, collected per node, and handed to a terminal
that turns it into an artifact. Two things have to be true of the surface that does this, and
neither was true of the code it replaces.

**The realization predicate must read the DECLARATION.** A delivery class realizes only on
declared content, never on structural shape. The predecessor asked whether a
key's value was an attrset carrying an `imports` list — a shape test. It read clean on the
contentless arm only because gen-aspects happens to render a declared-but-unset class as `null`
rather than fabricating an empty deferred module: a representation choice in *another library*,
guarded here by a tripwire watching that choice. On a second axis it was simply wrong. A key
declared `category = "channel"` rides its value verbatim, so a channel carrying a module — the
cross-framework exchange payload the category exists for — was projected as a delivery class and had
its terminal called. A facet declared with a permissive option type does the same.

**The contribution order must be DECLARED.** The binding merge was a hardcoded positional `//`
chain whose only statement anywhere was a gloss in a header comment. It was compliant in kind
(ordered, positional, no strength lattice) and what it owed was that the order be explicit.

## The published surface

|                                                                                                                        |                                                                                                           |
| ---------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------- |
| `project { selectNodes ?, deliveryClasses ? {}, instances ? {}, order ? "shortlex", handledElements ? {} } cnf values` | the flat aspect registry + the per-node build projection, over the include closure of each node's members |
| `realize { bindings ? {}, refinements ? {}, layerOrder ? …, extraModules ? {} } terminals projected`                   | class-major artifacts, `{ <class>.<node> = artifact; }`                                                   |
| `forward { routes ? {}, unresolved ? [] } terminals projected`                                                         | `{ projected, diagnostics, check, openRoutes }`: routed content placed in the projection                  |
| `defaultLayerOrder`                                                                                                    | the contribution-order declaration, readable                                                              |

`handledElements` acknowledges include tags already consumed by the framework.
Each key must pass `gen-aspects.mkIncludeElement cnf` and have the value `true`. Acknowledged sites contribute no delivery item. Reaching any
other element refuses with its source, position and tag. The empty default leaves
ordinary include handling unchanged.

### the include closure

A node receives the content of its members **and of everything they include**. `project` follows
gen-aspects' published include sites (`projectionFacts`' `includeSitesOf`) breadth-first from the node's
members, in declared order:

- a **reference** to an aspect delivers that aspect, once per node however many paths reach it; an
  include cycle between named aspects terminates;
- an **edited copy**, an aspect included by value after `//`, delivers what the copy says, its classes and its own
  includes, at the nodes that reach it: `includes = [ (config.aspects.role // { nixos.marks = [ "new" ]; }) ];` gives `new`.
  A node takes one body for one aspect, the first it reaches (gen-aspects, "Edited copies of registered aspects"), and two that
  visibly differ are refused by name. In a tree that declares a cut key, a reading without `instances` does not see an edit of
  class values alone: the aspect's registered classes are delivered. Hand `instances` there. Where a copy and its original are
  both in reach, the order of a node's members says which comes first. A property on a whole class of a copy, as `mkForce`, ends at the copy.
  Three things in a copy are refused where that class is asked, and nowhere else: a raw function at a class key,
  or as a part of a `mkMerge` there; a class
  written anew, or taken away, while the function its source wrote there still stands in the list; and a list written anew
  without the function of a class the copy kept. Declare such an aspect separately, as `aspects.fresh = { … };`, and
  include that;
- **inline content** written at an include position (an aspect literal, or the part gen-aspects
  coerces a split aspect's `{ config, ... }:` definition into) is delivered at its position, and
  its own includes are followed the same way, so an aspect split across modules delivers every part.
  It is an **anonymous declaration**, a node of its own: gen-aspects keys static unnamed content by
  where it was declared, an applied body's unnamed content under its instance
  (`<instance>/includes/<i>`), and named content by its class, one node however many static takers
  and instances hold it. A node reaching it twice receives it once, unless its own copies differ (by
  gen-aspects' `sameCopy`): then it receives each differing copy, under one id. Where equal copies sit
  in several instances, the kept one also leads to the parts the others include, in the order the node
  reaches those instances: a part for ann and one for bob, also where another way brings it, and also where
  a copy was dropped with the value or the package around it. So a path through a kept copy does not say
  whose a part is, its `eid` does. The named value
  delivered is the one this node reaches, as it was written there; another node's copy never replaces
  it at that position, and what it holds is read from that copy. Copies in guard bodies are read in
  the order of the declaring guard's id, include positions compared as numbers: among one
  declaration's inline guards that is written order, while guards declared as separate aspects are
  read in the order of their ids. Of two copies Nix calls equal the first in that order wins. They can
  differ in what `==` ignores: a number's form, and above 2^53 its value (an integer beside the float
  it rounds to); a string's store dependency; and a package's attributes other than its output path,
  since two packages with one output path compare equal. Content nested past gen-aspects' depth
  budget is no node and stays a position;
- a reference into a tree this one does not hold is **refused by name** (federate the trees first);
- a **parametric aspect** (a guard, or an aspect folded into a guard carrier) is delivered through
  its **instances**, read from `instances`, gen-aspects' instance relation (`instancesFor`): at the
  node, the instances `reaches.<node>.<aspect>` lists; inside an instance, those the relation lists
  for it AT THAT NODE, `nestedAt.<node>.<instance>.<aspect>` (a nested include fans out at the meet
  of its vertex and the reading node, so one shared vertex has nested edges per node). Each instance delivers its vertex's `entry`, and its includes are
  followed the same way. A static aspect is always reached at node scope, wherever it is reached from.
  `project` reads the relation and never mints an instance;
- where the relation lists no instance, the reach reads the relation's **decision**, `declined`: a
  guard the relation declined there (its condition decided FALSE at every tuple tried) **delivers
  nothing**, as an edge whose condition is off is no edge at all. Otherwise the reach **refuses by
  name**: a scope it was never handed (no `instances`, a node missing from `reaches`) and a guard
  carrier by the no-instance door; a first-order guard in a handed scope that the relation neither
  lists nor declined by the **undecided** door, which names its two causes: the relation never walked
  it there (a member omitted from the scope, another tree), or its condition tests a coordinate that no
  entry of the relation's `suppliers` supplies, which is refused rather than called FALSE. The message
  lists the coordinates the condition tests, so a misspelt name is read there. Where the relation says why
  it left a reach undecided (`undecided`), that text is the refusal; so it is where a function in a plain aspect's
  list is decided by no condition. `declined` decides only that choice, and
  is never folded, counted or ordered;
- a guard written at an include position is an **anonymous parametric declaration**, keyed at that
  position: gen-aspects publishes it as a node with an edge from its host, and it is delivered
  through its instances like a named guard. It is for whom the one who includes it is, as a named guard is (gen-aspects, "A function in a plain aspect's list"). A named guard included by value is an edge to that
  guard. An include element that is **neither a reference nor inline aspect content** is refused by
  name: a guard carrier (a split aspect's value) included by value, or a guard left in an instance
  body, has no declaration the relation can hold an instance of; any other value there (a list, a
  number) is no aspect. A `{ host, ... }:` include is refused upstream by gen-aspects.

**The caller's obligation.** `instances` must be minted over the same `values.aspects` and `cnf`,
the same members, the same sources and the same `containment` (the entity graph's one-step
containment, with each entity's argument bindings) that `project`'s nodes stand for. `project`
detects a member a scope omitted and an id the relation's tree never walked, both by the undecided
door, and an instance `reaches.<node>` lists that the node's include sites never reach, by the
projection-parity door below. It cannot detect a wrong source or containment record (it never sees a source, and it carries `containment` and `innermost` to `forward` unchecked against the nodes), nor a relation over
another tree that walks the same id: one that decides it FALSE delivers nothing, and one that lists
an instance delivers that tree's content, both at rc 0. At its root, `project` checks the
relation's fields and the shape of `byNode`, `containment`, `innermost` and `cut`. Reading
`bindings` leaves the receiver row and fleet instance maps unread.

`instances` refuses by name when it is not the record `{ byNode; vertices; instantiates; reaches; nestedAt; declined = { reaches; nestedAt; }; containment; innermost; cut; }` of attrsets (`cut` is `null` when nothing is cut; a relation from an older gen-aspects, which says nothing of cuts, is refused, never read as nothing cut), and where the order query's edges read it: an edge set, edge list or declined list of the wrong
type, an id that is not a string, an id with no vertex, a vertex without an attrset `entry`, and an
instance listed under an aspect its `instantiates` edge does not name.

**What is cut is not delivered.** An aspect can list others that are not to be visited below it, under a key
your `cnf` declares with `category = "cut"`, and a scope can list some for itself (gen-aspects, "Cutting an
aspect out of a subgraph"). `instances.cut` states what was cut; no reader applies it again. A cut target is no
item, no successor and no pending aspect of the place it is cut at, and nothing behind it is asked: an undecided
guard, a function that throws or a reference into another tree there refuses nothing. Another way to the same
aspect still delivers it. Where several equal copies of a named value arrive as one, the copy leads on to what any
of them still reaches. Ids do not change, and no item says that something was cut above it.

A copy counts at every place it is written at, for what it lists there, also where it was dropped with the copy around
it. That matters for packages: two with one output path are equal to Nix although they include unlike things, and one
can stand inside the other. The node has the first, which leads to what it includes itself. Another copy keeps such an
include open below a cut if it includes it too. What only the other copy includes is no item of its own, but it still
opens the way for an equal value that the node has. A guard written in the value stands at as many places as the value,
and each opens its way.

In a function's body the relation applies no such guard. The same guard in an aspect answers for it, unless a cut stops
something behind that one, at the guard or further on. Whether the function's way is cut too is not known then, so the
node is refused, also where the answer would be whole because the same thing comes another way or is cut for the whole
node, by the value, or by the aspect behind the guard. `membershipGraph` then refuses `undecided` too, which a reader asks
before a no: `itemAt` alone says `null` for what only the function's way would bring. The way out is to declare the guard
as an aspect and to name it in the value: then every way has its answer.

*Successors are the union of all routes.* Following them from the roots gives what the node has. No answer about a
single route is promised: with `a` cutting `x` above a shared `s`, and `b` listing `s` too, a walk from `a`'s item
along `successors` goes on through `s` to `x`, which only `b` brought.

An aspect that lists something to cut is refused by name where `instances` is not handed, or does not know the
node: its content would otherwise be delivered as if nothing were written.

A relation written by hand says what was cut as gen-aspects does, for each node:
`cut.<node> = { decided = { <place> = [ <aspect id> ]; }; pending = { <place> = [ <aspect id> ]; }; }`, with `{ }` for
a map with nothing in it. A record of another shape is refused by name where it is read; the record of a node nobody
asks for, and a map nobody needs, are not looked at.

**Two queries produce the element list.** Both are receiver-rooted queries through the one
resolution calculus, gen-scope's `resolve` in mode `reachable`, and both read the instance relation,
the materialised projection gen-aspects publishes.

- **Membership.** `(members | reaches) (includes | nested)*` over one graph lifted per call from
  `projectionFacts` (the graph record, read without the dead-nested lint) and the instance
  relation, in which an instance is lifted once per node that reaches it (an instance at a node
  `[ node iid ]`), so the lift is linear and its `nested` edges are the node's. Its answers, read
  as a set, are the node's projection: their order never reaches the output.
- **Order.** `members includes*` over one scope per node whose vertices are that projection, plus
  the inline positions that are no node. Its edges are the node's members in declared order, then
  each vertex's include sites in site order, and its answers in first-reach order are the node's
  element list. The projection is complete before this scope exists, and it bounds what the scope
  declares without removing any edge.

Where the two disagree the node **refuses by name** (the projection-parity door): either the
relation lists an instance the node's include sites never reach (minted over other members or
another tree), or an include site leads to a vertex the membership query never reaches. A shared
graph cannot carry the order by itself, because a node-scope instance hangs off the receiver rather
than its include site, so the order query is per node. An anonymous declaration is a vertex like any
node (an applied body's content one vertex shared by every node that has the instance), so the door
counts it; inline content that is no node is not a vertex, and the order query delivers it at its
position.

**The price, stated.** On a node that reaches a static diamond, a node-scope instance and a nested
one, reading every node's `classes` and `elementIds` costs 5,453 thunks per node (host Nix;
Determinate identical, Lix within 0.4%), linear in the node count. Reading one node costs 925 per node of the call (the
membership lift's vertex list) plus 1,432 for its order query. That is the graph layer only; an
entity's class fixpoint, which this does not touch, dominates its cost. gen-delivery is not yet a
member of the hub's perf bench, so no bench row measures this.

**Element identity.** Each node entry carries `elementIds = { <delivery class> = [ <id or null> … ]; }`
beside `classes`, with the same keys and, per class, one entry per delivered module at its position:
what the node delivered, by identity. A named aspect's entry is its facts id, an instance's is its
vertex id, and inline content's is its anonymous declaration's id; it is `null` only for inline
content that is no node (a named literal, content past the depth budget), whose position is an
address, not a name. Where a node receives several differing copies of one id, the first has the id and
each later one `{ id; copy; }`, `copy` counting the earlier ones, so an entry's id is `e.id or e` and an
entry used as a key is an error, never a copy lost. Two of a node's
copies share an id only while the whole tree's copies make them one class, so another node's include can turn
a later entry from a string into the record (never add, drop or move content): always read `e.id or e`. `instanceIds` stay strings and repeat, as an aspect
and its inline content always have. Delivery is the
relation *node delivers element*, where an element is a named aspect or an instance (van Antwerpen
2018's instantiation scopes), and `classes` and `elementIds` are its two projections over one element list,
so they cannot disagree; one instance that two nodes reach is one id in both nodes' lists, which is
how shared evaluation is observed. `realize` reads only `classes`.

**A priority on a whole class ends at its aspect.** `nixos = mkForce { … }` ranks what one aspect says of `nixos`
and nothing beside it. A function of the user has one instance for each user, and those rank against each other at
the node that receives them: where ann's value is forced and bob's is not, the host has ann's, and bob has his own.
An instance that is outranked delivers an empty module. A function in an aspect's list ranks with its own instances
below the same instance of that aspect, and named content ranks with nothing. Below a function of the user, ann's and
bob's stand side by side: in `x = { user, ... }: { includes = [ ({ user, bobbin, ... }: { nixos = …; }) ]; }` a force on
one of ann's bobbins drops ann's others and leaves bob's. Below `x = { host, ... }: …` it drops bob's too. A function
that reads only what its holder takes is content of the holder and ranks with nothing. `project` does this for
`classes`, which `realize` reads. To override other aspects,
put the priority on the option (`nixos.packages = mkForce [ … ]`), which the host ranks as ever. An `entry` of
`contentGraph` and `membershipGraph` is the relation's own: a class value there still carries the priority, and
evaluated beside others it acts on them all. Take class content from `classes`.

**A `mkMerge` at a class means its parts.** `nixos = mkMerge [ … ]` delivers what each part says, in a plain aspect, a
function, a guard and named content alike. A part is any module: settings, a function, a path, or one with `imports` or
`options`. A condition over settings, over a function or over a `config` stays unread here, so it may ask what the host
itself came to; `meta` beside settings is a setting, and beside `config` it stays under the condition with it. Over the
other kinds of part the condition is read to load the host, so there it cannot ask the host: the evaluation recurses
without end, and `tryEval` does not catch it. They are a part with `imports` (written, or returned by a function),
`options`, `key`, `_class`, `disabledModules`, `freeformType` or `require`, a part that is a path or a string of one, and
a part that is `null`. An `entry` of `contentGraph` still holds the merge as it was written.

Three limits. `mkMerge [ null (mkIf false …) ]` is nothing in a plain aspect and refused in an applied one. As a part,
`mkForce (mkIf true m)` is refused where `m` is more than settings (a function, a path, or a set with `imports`, `options`
or `config`); write `mkIf true (mkForce m)`. In a plain aspect, a priority or an order around the merge
(`mkForce (mkMerge …)`) leaves it as written: where every part is settings gen-merge takes it and nixpkgs refuses it,
and with a function, `imports` or `config` among the parts both refuse it.

A `mkMerge` costs only where it is written: 0 without one, and 3 thunks and 304 B for each instance whose class is a
merge of two settings (gen-merge, over the same merge handed on as written). A merge with a function costs 6 thunks and
376 B for each instance, and one with an `imports` 6 and 392 B, over the same parts written by hand as `imports`.

**Fan-out siblings** are delivered in the relation's edge order, which gen-aspects derives from
`containment`: the descendants' identifiers in canonical order (ruling 13), never by identity or
instance id, so the order is invariant under presentation by construction. A terminal's list merge
reverses module order, so a list option realizes the siblings in that order **reversed**, as it does
a node's members.

A member is an aspect **identifier** (its key), resolved through `projectionFacts`' `nodeIdOf`; a member
naming no aspect, or written as a declaration value, is refused by name. Every refusal fires only
for a node that reaches the bad include. The order is breadth-first by default, and that default is
reversible.

**The delivery relation and its two orders.** `project` publishes, beside `instanceIds`, the graph
each node's order walks, `contentGraph.<node>`. Use it to enumerate contributions and deliver
classes together. Both reads share the full traversal. The receiver's membership query,
`membershipGraph.<node>`, has the same fields and adds `itemAt` and `occurrenceAt`.

```nix
{
  roots = [ itemKey ];
  items.<itemKey> = { successors = [ itemKey ]; eid = elementIds entry; oid = contributingInstanceId; entry = content; };
  undecided = {
    roots = { aspects = [ aspectId ]; successors = [ itemKey ]; };
    items.<itemKey> = { aspects = [ aspectId ]; successors = [ itemKey ]; opaque = bool; };
    behind.<aspectId> = { aspects = [ aspectId ]; opaque = bool; };
  };
}
```

Its items are every item the node reaches: named aspects, instances, inline content (an applied
body's `<instance>/includes/<i>` included) and positions that are no node. Roots are the members'
reaches in authored order, and successors follow authored include position, the relation's instance
order within a site, with repetitions kept. An item is there once for all who include it, and its `successors` are all that
its includes stand for at this node, for anybody, each function written in a body at the place it is written at: right for counting and delivering content, and no answer about one who
includes it ([below](#what-one-occurrence-leads-to)). `eid` and `oid` are the `elementIds` and
`instanceIds` entries, and `entry` is the content the item delivers, so a consumer reads content
from the record and never resolves an id itself (a priority on a whole class is ranked in `classes` alone). An item key is opaque and names one
delivered item within this one record: it is no identity, so it is never stored, published, parsed, or
compared across nodes or evaluations, and no module `key`: two nodes' keys can be equal. **An id may repeat within a node** (as
`{ id; copy; }` in `elementIds` and `eid`, as an equal string in `instanceIds` and `oid`), so a consumer that indexes, deduplicates or stamps a module `key` by id drops content:
keep the list, or index by the item key inside one reading of the record, and wrap a delivered row
without a key (gen-bind `wrapIdentity { isAnon = true; }`).

**One graph, two views.** `membershipGraph.<node>` is not a second record of who has what. It is the
part of the same relation that this node reaches, and it reads another node only where the answer
depends on it. Where both views answer, the answer is the same, and what is undecided in one is
undecided in the other.

For a listed receiver, its row in `instances.byNode` is the authority. The row's `supplied`, which a
relation made by hand may leave out, names each aspect whose body here is an edited copy: `{ holder; pos; sites; }`, the
element at the include positions `pos` of `holder`, and what the copy's own includes lead to. `project` reads the body there. To alter a relation by hand,
edit that receiver's row. A change to a fleet map alone is not read by delivery from that row.
Two receivers can see different placed guards under the same instance id, so join each guard to its instance by receiver and instance id.

**A comparison that cannot be made.** Two copies of a named value that one instance holds, or that two static
aspects write, are compared by their content. That can fail in a way nothing catches: an `abort` or a missing
attribute in a leaf (a `throw` only makes them two). `project` then refuses the node. `membershipGraph` asks
for a comparison where the question is about that name: `itemAt` answers for every other key, for the first
copy, and says `null` for a key of no item; `roots`, `undecided` and the other nodes answer too. Refused is
what the comparison decides, never a wrong count:

- the second copy and what is written in it, and what no other way brings; a successor that is the second copy
  is refused where it is read, not the list;
- what the first copy leads to, where a cut stops something at either of them;
- the number, and so the key, of a later copy of another name `q`, where whether the second copy's `q` counts
  depends on the comparison. A `q` written before the second copy, and every other name, keep their numbers; a
  `q` that is first written in the second copy waits for it as a later one does. Two copies that include
  unlike lists are two, and nothing waits: another number of elements, other names, other aspects. What the
  elements hold does not say it, since a third copy can be the same as both;
- `items`, a set, which has all its keys at once: `items ? key` and `attrNames items` need every count.

None of these can be caught: only making the comparison says that it fails, so the failure passes through, as
in `project`. Where a number waits for it, the error trace names both, the value compared and the one whose
number depends on it. The ways out are to bind the compared value once and include it twice, to give the two
different names, or to make what they hold readable.

Copies held by different instances are told apart by their digests, and a digest that cannot be read can
still refuse the whole node.

**Which graph to read.** Ordinary delivery, `instanceIds` and `contentGraph` share the row
projection for a listed receiver unless it reaches the same placed guard name from two places.
That case and receivers without a row use the full projection. Explicit reads of the fleet
instance maps check the fleet.

`realize` checks class presence across all receivers to produce precise class keys and extent.
A broken receiver can therefore refuse realization for every receiver even when another receiver's
projected classes are readable. In a tree with a named value, reading ids can require every
aspect for the name census. Where undecided written functions leave two parts pending in a holder,
enumerating graph items can read the fleet to determine which items that receiver holds.

Use `g = projected.membershipGraph.${node}` to answer a question that may itself decide an include
list. It opens the receiver's `instances.byNode` row. Follow keys from `g.roots` with `g.itemAt key`: that
compares only the names on the way. A known item comes from the local table. On a miss the lookup consults
the exact table where two parts are pending in one holder, and returns the item or `null`. That says only
whether this key is in the table. Use `undecided` for a pending reach. Use `g.items` to enumerate every key;
it needs every comparison at the node, so ask it for a list and never for one answer.

#### What one occurrence leads to

`g.occurrenceAt key` answers for whom: does ann's `shell` lead to bob's `greeting`? The items cannot say it, since `tools`,
which both include, is one item. An occurrence is an item and for whom it was included.

```nix
g.occurrenceAt key = null | { item = itemKey; successors = [ key ]; }
```

A key is a root of `g`, or a successor of such a key; read the content with `g.itemAt item`. Follow it as you follow the
items, and no step leads to what is somebody else's:

```nix
reach = key: map (x: x.key) (builtins.genericClosure {
  startSet = [ { inherit key; } ];
  operator = x: map (key: { inherit key; }) (g.occurrenceAt x.key).successors;
});
```

- `null`: this node has no such occurrence. Two keys give it: a root that the node did not ask for itself, which another
  way brought, here or at another node; and a plain aspect's item that is no root.
- A cut acts on the way it stands on: if ann reaches one occurrence twice and only one way cuts `greeting`, the occurrence leads
  there, by the other way. A named value that several wrote is one item, and for each of them it leads to what stands in
  the copy that one wrote, under the cuts around that copy.
- It opens no entry, refuses where the item's own successors refuse, and reads gen-aspects' `byNode.<node>.occurrences`; a
  relation without it is refused by name when a key is asked.
- A function in a plain aspect's list is for whom the one who includes that aspect is, and its successors are that one's.

One undecided function beside a known include leaves the known edge available through
`undecided.items.${key}.successors`. With two such functions another receiver may settle the
holder and give the second position a content key. Listing the keys, looking up that position
or reading that edge list can then need the peer. If the parts have different parents, a
pending row can disappear. Looking up any edge in `undecided.items` then needs that receiver’s
complete set of pending keys, even for a separate holder with only one part. Roots and lookups
of known items stay local.
An `eid` can require peers to assign a copy number. Exact open evidence and the value of a
nested function can also depend on other readers.

**An aspect missing from `items` is not always absent.** A reached guard that the relation neither
lists nor declined is undecided: the order refuses it by name, and so do the `roots` or the
`successors` that would hold it, but `items` only lacks it. `undecided` names what `items` cannot
show. `items.<itemKey>` is there for each item that includes such a guard, or an include the order
refuses because it names no aspect of this tree (a guard left in a fired guard's body, a reference into
another tree), which its `opaque` says. `roots` stands for the
members: `aspects` are the undecided guards, `successors` the keys the decided includes lead to, so a
walk that takes these in place of the record's own reaches every item and meets no undecided door.
`behind` holds each undecided guard and all that stands behind one, with what each includes, inline
content followed through its own includes; `opaque` says that it also holds an include that only a run,
or another tree, could name. Asked whether a node has an aspect, a reader answers yes if an item stands
for it, refuses if it is in `behind` or anything there, or any item's row, is `opaque`, and answers no
otherwise. What a cut stops whatever the guards turn out to be is not in `behind`, so the answer for it is no. An item that is an instance stands for the aspect gen-aspects' `instantiates` gives for its
`eid`, and a guard written inline has an id in `behind` that `project.aspects` does not hold. Two limits, both refusals: a guard in `behind` is followed though its
own condition may be false, and where a node drops a repeated named copy whose parts it must compare,
one undecided reach still refuses its whole `items`.

`order` selects the element order over that one relation: `"shortlex"` (the default) by declared
position, `"preorder"` by first occurrence, depth first, visiting a node before its includes and
each item once across the roots (gen-graph's `expandPreorder`). Any other value is refused by name.
Both orders read the same successors, so every refusal fires under either. With roots `[ A B ]`,
`A → C → D` and `B → D`, the default delivers `A B C D` and `"preorder"` delivers `A C D B`.

### the delivery-class map

`deliveryClasses = { <node> = { <authored class> = <delivery class>; }; }` keys a node's content for
an authored class under the delivery class it names, so one projection realizes on several
terminals, for example one per pin. An absent map is `{ }` and an absent entry is the identity.
Content is still collected by authored class, so one authored class's list moves whole, in closure
order. `realize` reads only delivery classes, so `extent` and `extraModules` are per delivery class.

The map is data derived from the caller's values, never from the projection. These refuse by name:

- at `project`'s root: a map or an entry that is not an attrset, an entry naming a node the
  projection does not carry, an authored class not declared `class` in `cnf`, and a target that is
  not one string. The node set is read only when the map is non-empty;
- at the read of one delivery class: two authored classes **with content** at one node landing in
  that delivery class, where their contents would merge in one terminal. The node's other delivery
  classes and `bindings` stay readable.

An entry for a class the node has no content for is accepted and changes nothing: a caller cannot
know where content is without reading the projection. A delivery class with content and no terminal
is `realize`'s existing refusal.

### the realization predicate

A key of a flat-registry aspect entry is a delivery class **iff both**:

1. it is **declared** `category = "class"`, read through gen-aspects' single classification surface
   and never re-derived here; **and**
2. it **carries content** at that entry.

Shape is never consulted for classification. Limb 1 closes the wrong-category arms; limb 2 closes
the contentless arm independently of how gen-aspects chooses to represent absence — including the
fabricated empty deferred module, which is the state the Rider's hazard turns on and the state no
fixture built through gen-aspects can exhibit.

**The two absences go opposite ways, and collapsing them is the harmful reading.** Constructed with
**no category source** the surface refuses by name: a default there would silently degrade to the
shape test being removed. A **key** whose category is `null` is the ordinary state of a nested
aspect — `null` is gen-aspects' documented answer for an unregistered key — so it is simply not a
delivery class and nothing throws. The refusal owed for an unrecognised key already exists upstream
at schema construction; duplicating it here would throw on every nested aspect in the corpus.

### the declared contribution order

Three named contribution layers, folded least-specific first by `algebra.record.foldLayers`:

| layer        | what contributes it                                    |
| ------------ | ------------------------------------------------------ |
| `projection` | the projection's own `{ node = <resolved instance>; }` |
| `global`     | `bindings`, one attrset applied to every node          |
| `refinement` | `refinements.<node>`, the caller's per-node entry      |

`defaultLayerOrder` is `[ "projection" "global" "refinement" ]` — a declaration with a default
value, published so a consumer can read it rather than only override it.

**The order is TOTAL over the layers, in both directions, and both refuse by name.** Naming a layer
that does not exist refuses; so does omitting one. An omitted layer is a *deleted contribution*, not
a shorter list — drop `projection` and `bindings.node`, which the contract documents as always
present, silently vanishes and the terminal that reads it fails deep inside the target. The
precondition is a declared *total* order, and one direction guarded is not that.

The **global** and **refinement** layers are separate inputs, and that is a fix rather than a shape.
They used to be one attrset carrying both, with per-node refinements under node-named keys and a
runtime `isAttrs` guess telling them apart. The consequence was admitted in the predecessor's own
header: a node-named refinement key also rode into every node's merged bindings as a literal
binding, surprising whenever a formal happened to share a node name. An explicit layer list cannot
be written while one layer is nested inside another.

**The fold is not written here.** `record.foldLayers` is an ordered layer list, last wins, no
strength lattice, unknown per-field strategy refused by name. What this surface writes is the layer
*declaration*. No `strategies` are passed: the default is `replace`, measured equal to the
positional chain this merge has always been.

### the terminal contract

| field          |                                                                               |
| -------------- | ----------------------------------------------------------------------------- |
| `name`         | the node's registry key                                                       |
| `modules`      | this class's deferred-module list, opaque and unforced                        |
| `bindings`     | the contribution layers folded in the declared order                          |
| `extent`       | the realized set for **this class only**; its spine is the class's node keys  |
| `extraModules` | the extras addressed to **this class** at this node (`[]` when absent)        |
| `passthrough`  | the target-owned channel, present iff the node's projection entry carries one |

### the addressed inlet

`realize`'s `extraModules` is **class-major**, `{ <class>.<node> = [ module ]; }`, the output's own
coordinate: `extraModules.a.n` lands in `realized.a.n` and nowhere else. It is how a value crosses
from one class to another — the caller adapts it and addresses it to the target class. Extras
supplement a realization and never create one, so an address that names no point of the realization
refuses by name: a class value that is not an attrset (extras are class-major), a class with no terminal, an unprojected node, and a
node with no declared content for the class.

Declared content is an address too. A node whose projection carries content for a class with no
terminal refuses by name, where it would otherwise vanish from the realization. The refusal is
forced with the result itself, so any read of it, including its class names, sees it; it reads each
node's class names, never the content of a class that has a terminal.

The inlet is opaque. It holds that no crossing is implicit and that an explicit one lands only where
it is addressed; it does not check that the caller adapted what it addressed.

**Neither an address set nor a projection may be derived from `realize`'s own output.** The checks
read every address before the realization they guard can be observed, so a self-derived one diverges
with an uncatchable infinite recursion. Derive the addresses from the projection, and the projection
from the values.

### forwarding

`forward` sits between `project` and `realize`: `project → forward → realize`. It is a data-only transformation of
the projection. It returns the projection with routed content placed, which one unchanged `realize`
consumes, and beside it values no target reaches:

| field         |                                                                                          |
| ------------- | ---------------------------------------------------------------------------------------- |
| `projected`   | the projection, with each target's received content appended to its class list           |
| `diagnostics` | data: `cycles`, `affected`, `refusing`, `unresolved`, `unrouted`, `excluded`, `withheld` |
| `check`       | `true`, or a refusal naming every failing route, and every target to read for its reason |
| `openRoutes`  | the subtree routes classified open, by route identity                                    |

`routes` is destination-addressed and class-major, as `extraModules` is:
`{ <toClass>.<toNode> = [ route ]; }`. A route is the closed record
`{ name; producer; site; order; from; recipe; required ? true; }`:

- `name` and `producer` are strings, and the pair is the route's identity, so two producers'
  same-named routes into one target are two routes;
- `site` says where the route was declared, and is rendered in refusals only;
- `order` is the declaration order, a list of non-negative ints compared lexicographically; two
  routes into one target with equal `order` refuse by name;
- `from = { class; node; select; }` reads one cell, and `from = { class; subtree; select; }`
  gathers a subtree (below); `select` is `"cell"` (declared plus received), `"declared"`, or
  `{ instance = { node; class; id; }; }`;
- `recipe` is `{ importsAt = [ segment ]; }`.

`unresolved` lists the routes a resolver could not place, each
`{ name; producer; site; required ? true; status; reason; }`, with `status` `"N"` (no target),
`"E"` (excluded) or `"R"` (refused).

**A placement is structural.** `importsAt` is a finite list of segments, concatenated. A segment is
a string, or a record reading one name from a binding set, optionally walking `path` into it to a
string:

| segment                        | reads                                                       |
| ------------------------------ | ----------------------------------------------------------- |
| `"<name>"`                     | is the segment                                              |
| `{ captured = n; path ? []; }` | the bindings of the node the delivered instance came from   |
| `{ scope = n; path ? []; }`    | the source node's bindings                                  |
| `{ dest = n; path ? []; }`     | the target, `{ name; class; }`                              |
| `{ ref = n; path ? []; }`      | `captured` or `scope`, whichever binds `n`; both is refused |

A function, conditional or default segment is refused by name:

```
gen-delivery: forward: route example/motd: placement segment is a function; a placement is structural (no function, conditional or default segment in this slice)
```

Content arrives at a target as modules at the resolved path, `<path> = _: { imports = [ … ]; }`, so
the receiving class reads a module there: declare a submodule at that path, or place at `[ ]`,
the target's own level. A target's own content stands once at that level, where it was declared: a
route that brings it back there, as a subtree gather rooted at its own target does, adds nothing.

Every refusal raised while placing content is raised inside the target's own module: the target
refuses when read, and the rest of the realization stays usable. `check` gathers the failing routes,
and every target to read for its reason, in one value, so a caller can force it once instead of
reading every target.

### subtree routes

A `forward` route reads one node's cell with `from = { class; node; select; }`, or gathers a subtree
with `from = { class; subtree = <node>; select; }`: the cells of class `class` at every node the
entity-boundary rule reaches from that root, `select` applied per cell. Exactly one of `node` and
`subtree` is present, and each malformed shape is refused by name.

The rule is derived from the entity graph the projection carries (`containment` and `innermost`, from
gen-aspects' relation), never from a class or node name. Every containment entity is a boundary, and a
`marked` one is also isolated. A route is OPEN when neither its root nor its target binds an entity
(by identity): it crosses boundaries but never an isolated entity. Any other subtree route is
ENCLOSED and crosses none, so content inside one entity never reaches a receiver inside another
unless a route says so. A node is gathered when it is the root, or when every one of its innermost
entities is reached. The gathered cells follow the root, in reach order with ties by node name, and
the whole gather stands at the route's own declared `order`: each cell's position is read after it,
so a gather ties no other declared order and no other route is placed inside it. Each cell is
named `<name>@<node>` in refusals and in `chunk.route`. `forward`'s `openRoutes` lists the open routes, and `diagnostics.withheld` names every entity a
gather stopped at, its letter and the marks that stopped it: data, never a refusal. A subtree route
over a projection built without `instances` is refused by name, and so is one whose root or target
is a node the relation was handed no scope for: that node's entities are unknown, so the route can
be classified neither open nor enclosed.

## The names

Framework naming never becomes substrate vocabulary, so the three names the predecessor carried are
resolved rather than relocated.

- **`host` → `node`.** `node` is ruled substrate vocabulary: a position with attributes and incident
  labelled edges, of which a registry instance is a view. `host` is attested in the archived corpus
  only in the unrelated DSL-embedding sense ("host language"), so its presence there is not support.

- **`nodes` → `extent`.** The old name collided with the ruled term while meaning something else:
  the field holds realized *artifacts keyed by node*. The extent of a predicate is the set of
  objects of the universe for which it holds (Gelfond & Lifschitz 1988, stable model semantics), and
  realization is a predicate. **Precisely:** the field is not the extent — its *spine* is. Naming a
  container after its index set would mirror the error being corrected.

- **`osConfig` → `passthrough`.** No substrate term should exist for it. `osConfig` is a
  nixpkgs/home-manager identifier, correct as surface vocabulary *at the surface* and wrong as a
  pinned field in a substrate-facing contract. The contract carries one target-owned channel, opaque
  here, whose keys are the consumer's own. The name is minted from the ruling's own words and
  carries no theory citation.

- **`selectHosts` → `selectNodes`.** The same substitution applied to the formal that selects the
  node instances; `select` is the verb gen-graph's `selectEdges` already carries.

`modules`, `bindings` and `name` are out of scope: the module system's own vocabulary, the
substrate's relation vocabulary, and the member's key.

## What it does not do, and does not claim

- **`extent` is not on a governed query surface.** No mark, no narrowing operator, widening
  trivially expressible by a caller who holds the realized set. The suite pins the accessor's
  contract as built — per-class, lazy — and does not stand in for that surface.
- **It never evaluates.** The terminal does. Class bodies cross into a target's evaluation
  unforced, and this library is nixpkgs-lib-free with no sanctioned boundary at all.
- **It reads no declaration it was not given.** The key-category declaration arrives as an argument.
  This library republishes no gen-aspects accessor and no algebra constructor under a name of its
  own.

## Running the suites

```sh
nix develop ./ci --command ci                # the suites, guarded
nix develop ./ci --command ci --tests-error  # cells whose subject is an error MESSAGE, guarded
nix develop ./ci --command ci --tests-process  # the cost cells, one evaluator process each
nix-unit --flake ./ci#tests                  # the suites, unguarded
nix-unit --flake ./ci#testsError             # the error cells, unguarded
```

`ci` refuses when anything under a declared read root is unknown to git — any extension or name,
`_`-prefixed included — and the remedy is `git add` or a move. The bare `nix-unit` and
`nix flake check` forms are unguarded: they read a git-filtered copy of the tree, so an untracked
cell is silently absent and the run stays green.

Read the exit status **unpiped** — under zsh a pipeline's per-stage status is `$pipestatus`,
lowercase, and a piped read of `$?` reports the last stage instead of nix-unit.

```sh
cd ci && nix fmt -- --ci           # formatting, before every commit
```
