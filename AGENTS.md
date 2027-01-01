# gen-delivery agent sheet

> **Library class: reference-grade.** Deletion requires a domain argument — wrong abstraction, subsumption by another construct, or theory-unsoundness; a usage count is inadmissible as a deletion ground (P7, 2026-08-17).

The delivery-class realization surface. Six declared, unapplied root inputs (gen-algebra, gen-aspects,
gen-graph, gen-identity, gen-prelude, gen-scope); substrate injected; nixpkgs-lib-free.
`lib/default.nix` holds the projection and the fold as **one construct** — the realization
predicate lives in the first half and the fold that trusts it lives in the second — and
`lib/forward.nix` the data-only transformation between them, `project → forward → realize`. `lib/occurrence.nix` answers for
one who includes: `membershipGraph.<node>.occurrenceAt`, over the relation's `byNode.<node>.occurrences`.

## published surface

`{ algebra, aspects, prelude, scope, graph, identity }` in; `{ project, forward, realize, defaultLayerOrder }` out. Root `default.nix`'s
`wire ? { deps, fetch, lock }: import ./lib deps` formal is what hands this `{ algebra, aspects, prelude, scope, graph, identity }`
attrset to the library as `deps`, and it is also the shim's only outward channel — a formal is an
INPUT channel and cannot carry a value out, so the lock-parameterised `follows` resolver rides out on
the same record. Overriding `wire` is how a cell reads the shim's own formal-to-path map AND its own
resolver without a fetch, a restated path or a transcribed fold.

|                     | signature                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              |
| ------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `project`           | `{ selectNodes ? null, deliveryClasses ? {}, instances ? {}, order ? "shortlex" } -> cnf -> values -> { aspects, nodes, occurrenceIds, occurrenceGraph, membershipGraph, containment, innermost }`; closed options, required `cnf`, subject `values`; `deliveryClasses` is `{ <node> = { <authored class> = <delivery class>; }; }`; `instances` is gen-aspects' `instancesFor` relation, carrying containment and innermost; `order` is `"shortlex"` or `"preorder"`; `occurrenceGraph.<node>` is `{ roots; items.<key> = { successors; eid; oid; entry; }; undecided = { roots; items; behind; }; }`. `membershipGraph.<node>` adds `itemAt key` for a rooted lookup |
| `forward`           | `{ routes ? {}, unresolved ? [] } -> terminals -> projected -> { projected; diagnostics; check; openRoutes; }`; `routes` is destination-addressed and class-major, `{ <class>.<node> = [ { name; producer; site; order; from = { class; node; select; } or { class; subtree; select; }; recipe = { importsAt = [ segment ]; }; required ? true; } ]; }`; a `subtree` route gathers the cells of the nodes the derived entity-boundary rule reaches (`openRoutes`, `diagnostics.withheld`); `select` is `"cell"` (declared plus received), `"declared"` or `{ occurrence = { node; class; id; }; }`; `check` refuses by name when evaluated and no target reaches it    |
| `realize`           | `{ bindings ? {}, refinements ? {}, layerOrder ? defaultLayerOrder, extraModules ? {} } -> terminals -> projected -> { <class>.<node> = artifact; }`; `extraModules` is class-major, `{ <class>.<node> = [ module ]; }`                                                                                                                                                                                                                                                                                                                                                                                                                                                |
| `defaultLayerOrder` | `[ "projection" "global" "refinement" ]`                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               |

`project.aspects` is the flat registry, gen-aspects' cnf-aware view
(`(aspects.projectionFacts cnf values.aspects).registry`, the facts record `project.nodes` reads, empty when
there is no `aspects` surface): a declared value is never read as an aspect or forced, and no walk but
gen-aspects' own builds it. `project.nodes` is the per-node build projection,
`{ <node> = { bindings = { node = <instance>; }; classes = { <delivery class> = [ deferredModule ]; }; }; }`,
keyed by delivery class (the authored class unless `deliveryClasses` readdresses it at that node).
Every declared delivery class is a key of `classes`, of `elementIds` and of `occurrenceIds.<node>`: a key's
presence denotes the declaration, not populated content, and a declared class with no content at the node is
`[ ]`, so which classes hold content is read by content (`!= [ ]`), never by key presence.
Beside `nodes`, `project.occurrenceIds` is `{ <node> = { <delivery class> = [ <instance id> ]; }; }`, positional with
`classes`: each element's contributing instance, the occurrence attribution `forward` reads.
A consumer may extend an entry with `passthrough`; nothing here emits it.

## the two refusals, and why they are not one

| case                                                               | behaviour                                     |
| ------------------------------------------------------------------ | --------------------------------------------- |
| `cnf` absent — the surface was constructed with no category source | **REFUSES BY NAME**, at the projection's root |
| a KEY's category is `null` or is not `"class"`                     | **not a delivery class. No refusal.**         |

The second row is load-bearing. `keyCategory` answers `null` for an unregistered key *by contract*,
and an undeclared key is the ordinary shape of a nested aspect — a per-key refusal here would throw
on every nested aspect in the corpus, and it would duplicate a ruled refusal that already fires
upstream at schema construction. The delivery surface refuses on its own missing **input**; it never
adjudicates someone else's key.

The `cnf` refusal is forced by a `seq` at the projection's root rather than where the predicate
reads it. **A registry with no member aspects never reaches the predicate**, so a lazy refusal would
fire on the SIZE of the input instead of on the input's absence, and a small fixture would read
clean.

`layerOrder` is refused the same way and for the same reason — at `realize`'s root, both directions.
The order is TOTAL over the layers: naming an unknown layer refuses, and so does omitting a declared
one, because an omitted layer is a *deleted contribution* rather than a shorter list. Wired into the
per-node fold instead, the check would fire on the size of the input.

## the class discipline — `consume`'s class-discipline half, homed here

`extraModules` is **CLASS-MAJOR**, `{ <class>.<node> = [ module ]; }`: an address with the output's
own coordinate, so a terminal receives only what was addressed to its class at its node — the same
rule `extent` obeys. Extras **supplement** a realization and never create one (ADR-0028's Rider).

| limb          | carrier                                                                                                    |
| ------------- | ---------------------------------------------------------------------------------------------------------- |
| L1 tag        | gen-aspects' `class` key category, read through `aspects.keyCategory` — content declared under a class key |
| L2 same-class | `realize`'s fold — a terminal is handed `classes.<its class>` only                                         |
| L3 neutral    | the realization predicate — only `category = "class"` keys realize; a `channel` key rides verbatim         |
| L4 crossing   | caller code whose target is a DECLARED ADDRESS, `extraModules.<to>.<node>`                                 |

Every address must be a point of the realization, or it **REFUSES BY NAME**:

| #   | condition                                                          | forced                    |
| --- | ------------------------------------------------------------------ | ------------------------- |
| R0  | `extraModules.<c>` is not an attrset (extras are class-major)      | at the root               |
| R1  | a non-empty `extraModules.<c>` and no `terminals.<c>`              | at the root               |
| R2  | `projected.nodes` has no `<n>`                                     | on `realized.<c>`'s spine |
| R3  | `nodes.<n>.classes.<c>` is empty — `<c>` does not realize at `<n>` | on `realized.<c>`'s spine |
| R4  | `nodes.<n>.classes.<c>` is non-empty and no `terminals.<c>`        | at the root               |

A per-class map with no nodes (`{ d = { }; }`) is no address. The check reads names, never an extra
module. R2/R3 are refused at their OWNER's level: reading `realized.<c>` already forces the node keys
and every node's `<c>` list, so the check forces nothing that spine did not.

R4 is R1's content arm: declared content is an address of the implicit route, so content for a class
with no terminal refuses instead of vanishing from a fold that iterates `terminals`. It sits at the
root because it has no owning spine: a check on each `realized.<c>` would leave `realized.<c> or …`
and `attrNames realized` reading the drop at exit 0. So the result's WHNF forces the projection's
node keys and each node's class **set**. Terminal-first, it never reads the list of a class that has
a terminal, a content element or a terminal (`class-discipline`, both placement cells and the
restated spine cells).

★ **E2 IS HELD FOR THE IMPLICIT CROSSING ONLY.** The inlet is opaque: it cannot tell an adapted
module from an un-adapted one, so raw `<from>` content addressed to `<to>` **is delivered**. What is
held is that no crossing is implicit (`modules`), that an explicit one lands only at its address, and
that an address which does not realize refuses. Adapter *matching* is performed nowhere.

★ **DOMAIN RESTRICTION: an address set must not be derived from `realize`'s own output.** Forcing
the result forces `extraModules`' class names and each per-class map, and the projection's node keys
and class sets (R4); forcing `realized.<c>` forces the addressed node names under `<c>`. A
self-derived address set or projection therefore diverges — uncatchable infinite recursion,
measured across classes too — because a total check must read every address before the realization
it guards is observable, and no placement of the check admits it. Derive the addresses from the
projection, and the projection from the values.

## traps and measured facts

<!-- gen-citations:begin -->

|                                                                                                                                                                                                                                                                                                                                              |                                             |
| -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------- |
| **`deepSeq` does not evaluate a class body.** The rendered class value is `{ imports = [ { _file; imports = [ <lambda> ]; } ]; }` and a lambda is already in WHNF. A laziness cell built on `deepSeq` measures nothing; the control must **apply** the body                                                                                  | `ci/tests/class-content.nix`                |
| **A bare facet declaration never reaches the entry.** `category = "facet"` with no `option`/`module` in its keySemantics adds nothing under the key name, so a probe using the bare form reads a FALSE ABSENCE. Declared WITH a permissive `option`, a facet does appear at the entry's top level and the old structural predicate admits it | measured at `gen-aspects 29fc7cc`           |
| **import-tree skips any path whose basename starts with `_`.** A cell file named \_x.nix is collected by nothing and its absence reads as a pass                                                                                                                                                                                             | caught by a seeded-failure control          |
| **`checks.default` cannot host an `expectedError` cell.** The batch asserter forces every `expr` unconditionally, so a throwing cell with no `expected` CRASHES the gate instead of failing it                                                                                                                                               | `ci/tests-error.nix`, on `flake.testsError` |
| **A declared class with content is `{ imports = [ … ]; }` — exactly one key.** gen-aspects' `hasClassContent` (consumed, never re-derived here) tests the whole key set rather than `imports` alone, so a module carrying a definition beside an empty `imports` still counts as content                                                     | `lib/default.nix`                           |

<!-- gen-citations:end -->

## what the suites hold

| suite                                     | subject                                                                                                                                                                                                                                                                                                                                                                                                                                      |
| ----------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `declared-content`                        | the Rider through a REAL gen-aspects schema — the rendering half                                                                                                                                                                                                                                                                                                                                                                             |
| `realization-predicate`                   | the Rider through a HAND-BUILT registry — the predicate half, including the fabricated-empty state gen-aspects never produces, both wrong-category arms, and the input-absence / key-absence pair                                                                                                                                                                                                                                            |
| `carriage`                                | the terminal contract, the split weld, the rename observed at the SITES, and the target-facing key                                                                                                                                                                                                                                                                                                                                           |
| `contribution-order`                      | the declared layer order, the permutation pair, namespace separation                                                                                                                                                                                                                                                                                                                                                                         |
| `class-discipline`                        | no implicit crossing; the addressed crossing arrives at its class only (three terminals); the address check forces no module; content with no terminal refuses on every read, and forces no class list                                                                                                                                                                                                                                       |
| `extent`                                  | the accessor's laziness and its per-class narrowness                                                                                                                                                                                                                                                                                                                                                                                         |
| `class-content`                           | class bodies never evaluated (as a PAIR), multiple definitions per class per node                                                                                                                                                                                                                                                                                                                                                            |
| `purity`                                  | no nixpkgs anywhere under `lib/`                                                                                                                                                                                                                                                                                                                                                                                                             |
| `subtree-routes`                          | subtree routes over the real `instancesFor`, `project`, `forward` and `realize`: the open gather, the #694 control, both conjuncts, isolation, membership by identity, intersection, a gather at its own declared order (G1–G8; G5, G5′, G6 and the scope-less root or target refusals in `ci/tests-error-forward.nix`)                                                                                                                      |
| `forward`                                 | the first forwarding slice through the real `forward` and `realize`: (a″) emission, order, W1 vs W2, cycles vs legal exchange, key-scoped relays (G5r, K2, K3), occurrence-once, body-placed faults, C2, laziness, the grammar; sibling isolation and total diagnostics in `forward-isolation`; messages in `ci/tests-error-forward.nix`                                                                                                     |
| `doors`                                   | the two MIXED doors refuse a missing field, an unknown option and a non-set CATCHABLY, naming the door (goldens: `ci/tests-error.nix`)                                                                                                                                                                                                                                                                                                       |
| `occurrence-graph`                        | the published delivery relation and the requested order (den-hoag-zln6g): its domain, its laziness, three item-domain cells each against owner-only attribution plus the cut bypass, both disciplines, presentation permutations with swapped roots as the live control, equal-rank distinct items                                                                                                                                           |
| `two-views-one-count`                     | a named value written several times that holds what the identity mint refuses (a path, a package, a function, a float at 2^53): `membershipGraph`, `occurrenceGraph`, `project` and `realize` agree in names, ids, copy numbers and order, in both list orders; values that differ stay apart; an unread leaf stays unread                                                                                                                   |
| `a-nested-repeat-has-no-parts-of-its-own` | a named value inside a copy that repeats one outside it is delivered as that one, with its parts: `membershipGraph`, `project` and `realize`, in both list orders                                                                                                                                                                                                                                                                            |
| `one-name-is-asked-alone`                 | two copies of one name that cannot be compared cost their own name alone: `itemAt` for every other key, the roots, `undecided`, the first copy and the other host answer, beside a cut, parts, nested names, pending functions and an instance only a repeat holds; a key of no item is `null`; with a leaf that can be read `itemAt` is `items`, key for key (fixture: `ci/asked-alone-fixture.nix`; what is refused: `ci/tests-error.nix`) |
| `repeated-copy-keeps-its-parts`           | equal named copies in several instances: every user's part arrives; nothing arrives twice, and no plain id stands on two items of the record; where nothing is lost the order stays; the parts stand in user order whichever copy is kept; a part that arrives another way adds no route to the kept copy (the refusal of a repeat's undecided part: `ci/tests-error.nix`)                                                                   |
| `cuts`                                    | what an aspect cuts is not delivered below it and another route still brings it: every reading (`membershipGraph`, `project`, `realize`) in both list orders, each beside the control that keeps the content; nothing behind a cut is asked; equal copies, parts, copy numbers and undecided guards under cuts; refused where no relation answers                                                                                            |
| `a-cut-acts-where-a-copy-is-written`      | under a cut, equal copies lead on from the places they are written at and to what they list there: derivations of one output path inside each other and with unlike lists, `membershipGraph`, `occurrenceGraph`, `project` and `realize` alike in both list orders (cost: `nested-repeat` in `ci/tests-process.nix`)                                                                                                                         |
| `undecided-reaches`                       | the published record names what nothing decided: only an undecided aspect, or one behind it, is refused, inline content followed, excluded ones left out, an include nobody can name said at its item, each against a reader of the items alone; a decided condition is named nowhere; its edges lead to every item                                                                                                                          |
| `placed-guard`                            | a guard placed at a static include, delivered through its instances (den-hoag-42j86): per tuple, once across reaches, declined where FALSE, its body forced only where delivered; a named guard by value is an edge                                                                                                                                                                                                                          |

★ **The rename cells are SITE-SCOPED, and that is not stylistic.** They read the key set the fold
actually emits, never tokens in a file. A token-scoped version of the same claim goes green by
renaming *correct* uses of the ruled term elsewhere in a tree — it passes on the broken outcome.

★ **The weld cells are the ones that catch the wrong fix.** `carriage` carries two adapters over one
carriage: one built on the split weld, one that renamed *through* it. Their target argument sets
differ (`nodes` against `extent`). Without that pair the correct migration and the sweep-produced
one look identical from the carriage side, because the carriage is renamed in both.

## running the suites

```sh
nix develop ./ci --command ci                # the suites, guarded
nix develop ./ci --command ci --tests-error  # the error-plane cells, guarded
nix develop ./ci --command ci --tests-process  # the process-plane cost cells
nix-unit --flake ./ci#tests                  # the suites, unguarded
nix-unit --flake ./ci#testsError             # the error-plane cells, unguarded
```

`ci` refuses when anything under a declared read root is unknown to git — any extension or name,
`_`-prefixed included — and the remedy is `git add` or a move. The bare `nix-unit` and
`nix flake check` forms are unguarded: they read a git-filtered copy of the tree, so an untracked
cell is silently absent and the run stays green.

Read the exit status UNPIPED — under zsh the per-stage status of a pipeline is `$pipestatus`,
lowercase. Count `☢️` as well as `❌`: a cell that aborts the suite is a failure, not a skip. A run
reading `0/0` is a false pass; prove collection with a named failing cell before trusting a green.

## formatting

```sh
cd ci && nix fmt -- --ci
```

`--ci` fails on change *after* writing the change, so a first run that reports `1 changed` has
already applied it — re-run and read `0 changed`.

## Drift check

`nix eval --json .#lib --apply builtins.attrNames` — the form 23 sibling sheets publish —
**aborts here**. The library is a function of `{ algebra, aspects, prelude, scope }`, so the flake's `lib` output is
a lambda and the apply reads *"expected a set but found a function"*. The check has to supply a
substrate, and it supplies the ACCEPTANCE RUN's own — `ci/flake.nix`'s `gen-algebra`,
`gen-aspects`, `gen-scope`, `gen-graph` and the gen-prelude reached through gen-aspects, resolved through `ci/flake.lock` — rather than pinning a second one, which would make
the checked surface a different construction from the tested one. There is no `ci/repl.nix` here, so
the splice is inline; resolving a local flake from an expression is what `--impure` pays for. From
the repository root:

```sh
nix eval --json --impure --expr 'let ci = builtins.getFlake (toString ./ci); in builtins.attrNames (import ./lib { algebra = ci.inputs.gen-algebra.lib; aspects = ci.inputs.gen-aspects.lib; prelude = ci.inputs.gen-aspects.inputs.gen-prelude.lib; scope = ci.inputs.gen-scope.lib; graph = ci.inputs.gen-graph.lib; })'
```

Current output (verbatim):

```json
["defaultLayerOrder","forward","project","realize"]
```
