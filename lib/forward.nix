# gen-delivery — `forward`, THE FIRST FORWARDING SLICE (M1 imports-at-path, occurrence relays, the
# explicit whole-cell adapter): `project → forward → realize`.
#
# `forward { routes ? {}; unresolved ? []; } terminals projected → { projected; diagnostics; check; openRoutes; }`
#
# A DATA-ONLY transformation of the projection. It returns the transformed projection, which one
# unchanged `realize` consumes, and beside it two values no target can reach: `diagnostics` (data)
# and `check` (a value that refuses by name when evaluated). Nothing is built and applied later, so
# there is no `mk` constructor. A forward is CONTENT to a delivery class, never extras (ADR-0028
# unamended), and the projection that realizes a delivery class is this library's (ADR-0028), so
# the transformation lives beside `project` and `realize`.
#
# ── THE INPUTS ARE THE LOWER-LEVEL RESOLVED FORM ──
# `routes` is DESTINATION-ADDRESSED and class-major, as `extraModules` is:
# `{ <toClass>.<toNode> = [ route ]; }`, so a one-target read touches its own bucket and the buckets
# upstream of it only. A route is
#   { name; producer; site; order; from = { class; node; select; }; recipe; required ? true; }
#   name, producer  strings; ROUTE IDENTITY is R = (producer, name), stable under a refactor that
#                   keeps the declaration (D5). The bucket is assembled per R, never per local name,
#                   so two producers' same-named routes into one target are two routes.
#   site            where the route was declared; rendered in refusals, never compared.
#   order           the route's DECLARATION ORDER, a list of non-negative ints compared
#                   lexicographically (a declaration position path), supplied by the resolver above
#                   as a total order over the routes it emits per bucket. It is the declaration's own
#                   order (gen-view's `def.order` naming), not an order mark: no rank is supplied as
#                   an argument here. A TIE between two routes into one target refuses by name
#                   (ADR-0029: "a structural tie … is refused by name"). The bucket's list order,
#                   arrival order and traversal order are never read.
#   from            `{ class; node; select; }` reads one cell; `{ class; subtree; select; }` gathers
#                   the cells of class `class` at every node a subtree route reaches (SUBTREE ROUTES,
#                   below): exactly one of `node` and `subtree`, each other shape refused by name.
#   select          "cell" (W1: the source cell's declared PLUS received occurrences, the explicit
#                   whole-cell adapter), "declared" (W2: declared only, distinct and named), or
#                   { occurrence = { node; class; id; }; } (one occurrence by its source identity L;
#                   when L is not declared at the source cell, the route is an OCCURRENCE RELAY of
#                   what was delivered there).
#   recipe          { importsAt = [ segment ]; } — the M1 family only (D7).
# `unresolved` is `[ { name; producer; site; required ? true; status; reason; } ]`, the routes the
# resolver could not place (status "N" no target, "E" excluded, "R" refused). They need no address.
# A route and an `unresolved` entry are CLOSED records: any other key refuses by name, with the
# route or the entry (gen-prelude's shared `unknownOption` text). `from` stays open.
#
# ── OCCURRENCES ARE A VIEW OF THE PROJECTION ──
# A source cell (class c, node n) exposes its declared contribution as OCCURRENCES: one per
# contributing instance (`project`'s `occurrenceIds`, the element's host: a named aspect, an
# instance vertex), each the ORDERED GROUP of that instance's modules in the cell's list order.
# Inline content belongs to its host's group, so no positional `<iid>/includes/<i>` address is ever
# an occurrence. Source identity L = (node, class, instance id), keyed `toJSON [ n c id ]`: a
# reference tuple of already-minted identities, which mints nothing (ADR-0034, for addressing INSIDE
# this transformation only; an identity that crosses into a receipt key is minted where it crosses).
# Delivered identity D equals L across a relay and across `importsAt` (placement is destination
# metadata); the slice has no remap, so nothing is re-minted.
#
# ── THE ONE ROUTE DESCRIPTION (D2) ──
# A route r into T selecting at source S has an edge to every route r' into S whose delivery r
# selects: every one for "cell"; none for "declared"; for an occurrence L (declared at S or relayed),
# those routes into S that deliver L. Carriage follows these edges and nothing else, and the
# cycle analysis reads the same edges: a route LIES ON A CYCLE when it is reachable from itself in a
# nonempty path (gen-graph's `cycles` over the closed set of states the target reaches); a target is
# AFFECTED when its closure holds a cycle. An occurrence relay of L is analysed AND carried over
# key-scoped (route, L) states, which follow only the routes delivering L and do not stop at a cell
# that declares it. Two routes in opposite directions carrying
# independent declared occurrences form no edge, so legal two-way exchange is no cycle. Opaque
# evaluation dependencies (a module reading a peer through `extent`) are not routes: nothing here
# claims them.
#
# ── EMISSION: ONE WRAPPER PER TARGET, (a″) INSIDE IT ──
# A target (c, n) with a non-empty bucket receives ONE function-form module appended to its own
# class list. Inside it, at the target's own level, one function-form module per resolved path
# (`<path> = _: { imports = …; }`, arm (a)), each at the position of its first occurrence in the
# received order (routes by their declaration order; a W1 cell's received occurrences before its
# declared ones, recursively). Below the target, ONE function-form module per ROUTE at its inner
# path, holding that route's occurrences in the cell's order: den v1's M1 arm, one module per forward.
# Every refusal raised while forming them (a cycle, a placement conflict, a duplicate route, a tie, a
# refusing segment, an occurrence the source does not hold) is BODY-PLACED: the list spine reads the
# bucket's emptiness only, so `realize`'s per-class spine never forces a forwarding decision and an
# unrelated sibling stays usable. `forward` adds no module `key`: native dedup is the module system's.
#
# ── CONSUMED CONTENT IS NOT DROPPED CONTENT (C2, arm i) ──
# A class with no terminal realizes nowhere, and `realize` refuses its content by name. Content a
# route selects from such a cell is not dropped, so `forward` STRIPS exactly the consumed declared
# occurrences from it, and a received occurrence there is kept only when no route carries it on.
# Whatever is left refuses through `realize`'s own content check, unchanged. Reading such a cell
# inverts the destination table: it forces every route's `from` and `select` (structure), never a
# group or a module, and never a route check. A route that names no carried (class, node) with a
# well-formed `select` is UNPLACED: it consumes nothing, and its own check runs only in a stripping
# that leaves declared content, the read `realize` refuses anyway, so it names a candidate cause.
{
  prelude,
  graph,
  identity,
  scope,
}:
let
  inherit (builtins)
    attrNames
    concatMap
    concatStringsSep
    elemAt
    filter
    foldl'
    genList
    groupBy
    head
    isAttrs
    isFunction
    isInt
    isList
    isString
    length
    listToAttrs
    mapAttrs
    toJSON
    tryEval
    typeOf
    ;
  any = builtins.any;
  all = builtins.all;
  imap0 = f: xs: genList (i: f i (elemAt xs i)) (length xs);
  reverse = xs: genList (i: elemAt xs (length xs - 1 - i)) (length xs);
  setAttrByPath = path: value: foldl' (v: k: { ${k} = v; }) value (reverse path);
  # First-appearance unique over strings; `listToAttrs` keeps the FIRST of equal names.
  uniqueOrdered =
    xs:
    let
      first = listToAttrs (
        imap0 (i: x: {
          name = x;
          value = i;
        }) xs
      );
    in
    concatMap (i: if first.${elemAt xs i} == i then [ (elemAt xs i) ] else [ ]) (
      genList (i: i) (length xs)
    );
  lexLess =
    a: b:
    let
      la = length a;
      lb = length b;
      go =
        i:
        if i == la then
          i != lb
        else if i == lb then
          false
        else if elemAt a i == elemAt b i then
          go (i + 1)
        else
          elemAt a i < elemAt b i;
    in
    go 0;

  pre = "gen-delivery: forward";
  at = c: n: "${c}.${n}";
  rName = r: "${r.producer}/${r.name}";
  sitesOf = rs: concatStringsSep ", " (map (r: toString (r.site or "<no site>")) rs);

  # The projection's views of a node's classes (`project`'s `byClass`), dropped from an entry whose
  # classes this rewrites.
  projectionViews = [ "byClass" ];

  # The DECLARED keys of the two mixed resolved-form records, the keys `forward` reads (grammar
  # §v1.2: a record with a defaulted field is closed over its whole set). A slice that reads a new
  # key declares it here in the same change. `from` stays open: it has no optional field (§v1.2).
  routeKeys = [
    "from"
    "name"
    "order"
    "producer"
    "recipe"
    "required"
    "site"
  ];
  unresolvedKeys = [
    "name"
    "producer"
    "reason"
    "required"
    "site"
    "status"
  ];
  # Refuses with gen-prelude's shared text, naming the first undeclared key (attrNames order).
  refuseUndeclared =
    door: keys: x:
    throw (prelude.refusals.unknownOption door keys (head (attrNames (builtins.removeAttrs x keys))));

  forwardCore =
    o: terminals: projected:
    let
      unresolved = o.unresolved or [ ];
      nodes = projected.nodes;

      # ── SUBTREE ROUTES (den-hoag-esbvg, arm C2): a gather crosses entity boundaries by what the
      # route IS, never by a class or node name ──
      # The entity graph is the projection's, carried from gen-aspects' relation (one hand-off):
      # `containment` (one-step) and `innermost.<node>` (a node's innermost entities, by identity).
      # `null` when `project` was handed no `instances`, and a subtree route over it refuses by name.
      rawTable = o.routes or { };
      containment = projected.containment or null;
      innermost = projected.innermost or null;
      innerOf = n: innermost.${n} or [ ];
      # THE LIFTED WALK: one gen-scope evaluation per call, shared by every subtree route. Its nodes
      # are an ambient top and the containment's members; a member's parent edge points at its
      # containment parent, a root's at the top. Two letters read that edge, `within` and `across`,
      # walked `<letter>*` inbound, so the crossed entity's OWN marks decide (ADR-0026). The marks are
      # derived from `containment` alone (§2.2): every member carries `containment` (admits all but
      # `within`), a `marked` one also `marked` (admits neither letter). No author writes a mark, a
      # letter or a crossing, and nothing here reads a class or node name.
      topId = "top";
      vid = x: "e/${x}";
      entityOf = listToAttrs (
        map (x: {
          name = vid x;
          value = x;
        }) (attrNames containment)
      );
      liftIds = [ topId ] ++ map vid (attrNames containment);
      liftParent =
        id:
        if id == topId then
          null
        else
          let
            p = containment.${entityOf.${id}}.parent;
          in
          if p == null then topId else vid p;
      boundaryMark = {
        name = "containment";
        admits = l: l != "within";
      };
      isolationMark = {
        name = "marked";
        admits = l: l != "within" && l != "across";
      };
      liftMarks =
        id:
        if entityOf ? ${id} then
          [ boundaryMark ] ++ (if containment.${entityOf.${id}}.marked then [ isolationMark ] else [ ])
        else
          [ ];
      liftUp =
        _: id:
        let
          p = liftParent id;
        in
        if p == null then [ ] else [ p ];
      lifted =
        scope.eval
          {
            parseParent = liftParent;
          }
          {
            children = _: _: { };
            imports = _: _: [ ];
            marks = _: liftMarks;
            edges-within = liftUp;
            edges-across = liftUp;
          }
          {
            nodes = listToAttrs (
              map (id: {
                name = id;
                value = {
                  inherit id;
                  parent = liftParent id;
                };
              }) liftIds
            );
            nodeOrder = liftIds;
          };
      walkWf =
        mapAttrs
          (
            l: _:
            scope.wellFormed {
              alphabet = [
                "within"
                "across"
              ];
              expression = "${l}*";
            }
          )
          {
            within = null;
            across = null;
          };
      walkFrom =
        letter: start:
        scope.resolve {
          wf = walkWf.${letter};
          dataFilter = v: v.id;
          mode = "reachable";
          direction = "inbound";
        } lifted start;
      # A raw route into node n is a WELL-FORMED subtree route when it names itself, carries a valid
      # `order`, and its `from` holds `subtree` (a projection node) and no `node`, over a carried
      # containment in which the relation was handed a scope for both the root and n (a node without one
      # has unknown entities, and reading it as binding none would make the route look open: P3's law,
      # per node). Any other raw route stays as written, so `checkRoute` refuses it by name in its
      # bucket's body.
      subtreeOk =
        n: r:
        isAttrs r
        && isAttrs (r.from or null)
        && r.from ? subtree
        && !(r.from ? node)
        && isString r.from.subtree
        && nodes ? ${r.from.subtree}
        && isAttrs containment
        && isAttrs innermost
        && innermost ? ${r.from.subtree}
        && innermost ? ${n}
        && isString (r.name or null)
        && isString (r.producer or null)
        && isList (r.order or null)
        && all (i: isInt i && i >= 0) r.order;
      # THE DERIVED CLASSIFICATION (`openRoutes`, §2.6) and THE GATHER (§2.3, §2.7) of one subtree route
      # into node n. OPEN iff neither the root nor the target binds an entity (read by identity, through
      # `innermost`, whose entry `subtreeOk` requires at both); an open route walks `across`, an enclosed one `within`, and each conjunct only
      # narrows. The walk starts at the root's innermost entities, or at the top when it binds none; the
      # reached set is the union in first-reach order. A projection node is gathered iff it is the root,
      # or it binds an entity and EVERY one of its innermost entities is reached (intersection,
      # ADR-0026: a union would carry content across the mark that withheld one of them). Order: the
      # root, then by the first-reach index of the node's last-reached innermost entity, ties by node
      # name (a default, reversible). `withheld` names each walk's blocked edge by entity, letter and
      # mark, as data: a withheld node is no refusal.
      gatherOf =
        n: r:
        let
          root = r.from.subtree;
          open = innerOf root == [ ] && innerOf n == [ ];
          letter = if open then "across" else "within";
          starts = if innerOf root == [ ] then [ topId ] else map vid (innerOf root);
          walks = map (walkFrom letter) starts;
          reached = uniqueOrdered (concatMap (w: map (a: a.node) w.answers) walks);
          at = listToAttrs (
            imap0 (i: id: {
              name = id;
              value = i;
            }) reached
          );
          ok = m: m == root || (innerOf m != [ ] && all (x: at ? ${vid x}) (innerOf m));
          key =
            m:
            if m == root then
              -1
            else
              foldl' (a: x: if at.${vid x} > a then at.${vid x} else a) (-1) (innerOf m);
          markName = m: if isString m then m else m.name;
          withheldOf =
            w:
            concatMap (
              id:
              map (h: {
                node = entityOf.${id} or id;
                inherit (h) label;
                marks = map markName h.marks;
              }) (w.withheld id)
            ) liftIds;
        in
        {
          inherit r open letter;
          gathered = builtins.sort (a: b: key a < key b || (key a == key b && a < b)) (
            filter ok (attrNames nodes)
          );
          withheld = map builtins.fromJSON (uniqueOrdered (map toJSON (concatMap withheldOf walks)));
        };
      # Per raw bucket, aligned with it: each well-formed subtree route's gather, else null.
      subtreeMemo = mapAttrs (
        c: per:
        if !(isAttrs per) then
          { }
        else
          mapAttrs (
            n: b: if isList b then map (r: if subtreeOk n r then gatherOf n r else null) b else null
          ) per
      ) (if isAttrs rawTable then rawTable else { });
      # THE EXPANSION: a well-formed subtree route stands in its bucket as one one-node route per gathered
      # cell, in gather order, each `<name>@<node>` at the subtree route's own `order`, so carriage,
      # placement, stripping and every check read the one-node form unchanged. `select` applies per cell.
      # The cell's gather position is NOT folded into `order`, whose lexicographic space is the declared
      # one (a gather at [0] would tie a declared [0,1] and interleave a declared [0,0,5]): it rides beside
      # the route as `gather = { route; node; at; }`, a sub-key the sort and the tie check read after
      # `order` (`itemLess`). A route as written carries `gather = null`.
      expansion =
        if !(isAttrs rawTable) then
          rawTable
        else
          mapAttrs (
            c: per:
            if !(isAttrs per) then
              per
            else
              mapAttrs (
                n: b:
                if !(isList b) then
                  b
                else
                  concatMap (
                    i:
                    let
                      r = elemAt b i;
                      g = elemAt subtreeMemo.${c}.${n} i;
                    in
                    if g == null then
                      [
                        {
                          inherit r;
                          gather = null;
                        }
                      ]
                    else
                      imap0 (j: m: {
                        r = r // {
                          name = "${r.name}@${m}";
                          from = removeAttrs r.from [ "subtree" ] // {
                            node = m;
                          };
                        };
                        gather = {
                          route = rName r;
                          node = m;
                          at = j;
                        };
                      }) g.gathered
                  ) (genList (i: i) (length b))
              ) per
          ) rawTable;
      onExpansion =
        f:
        if !(isAttrs expansion) then
          expansion
        else
          mapAttrs (
            _: per: if !(isAttrs per) then per else mapAttrs (_: b: if isList b then map f b else b) per
          ) expansion;
      routes = onExpansion (e: e.r);
      gatherMemo = onExpansion (e: e.gather);
      # The gather sub-key of the i-th route of a bucket (null for a route as written).
      gatherAt =
        c: n: i:
        let
          g = (gatherMemo.${c} or { }).${n} or null;
        in
        if isList g then elemAt g i else null;
      subKey = x: if x.gather == null then -1 else x.gather.at;
      # The assembled order of two checked states: declaration `order`, then the gather position.
      itemLess = a: b: lexLess a.r.order b.r.order || (a.r.order == b.r.order && subKey a < subKey b);
      # Two states of one `order` are one subtree route's cells (never a tie), else a structural tie.
      sameGather = a: b: a.gather != null && b.gather != null && a.gather.route == b.gather.route;
      subtreeRoutes = concatMap (
        c: concatMap (n: filter (g: g != null) (subtreeMemo.${c}.${n} or [ ])) (attrNames subtreeMemo.${c})
      ) (attrNames subtreeMemo);

      # ── THE ROOT DOORS: names only (the `extraModules` R0 / R2 rule, restated for routes) ──
      _routesCheck =
        if !(isAttrs routes) then
          throw "${pre}: routes must be an attrset, destination-addressed and class-major { <class>.<node> = [ route ]; }, got ${typeOf routes}"
        else if !(isList unresolved) then
          throw "${pre}: unresolved must be a list of { name; producer; site; required; status; reason; }, got ${typeOf unresolved}"
        else
          foldl' (
            acc: c:
            let
              per = routes.${c};
            in
            if !(isAttrs per) then
              throw "${pre}: routes.${c} is not an attrset — routes are CLASS-MAJOR, { <class>.<node> = [ route ]; }"
            else
              foldl' (
                acc': n:
                if !(nodes ? ${n}) then
                  throw "${pre}: routes.${c} addresses node ${n}, which the projection does not carry — the forwarded content would be dropped"
                else
                  acc'
              ) acc (attrNames per)
          ) null (attrNames routes);

      rawBucketOf =
        c: n:
        let
          b = (routes.${c} or { }).${n} or [ ];
        in
        if isList b then b else throw "${pre}: routes.${c}.${n} must be a list of routes, got ${typeOf b}";
      # Every route check runs ONCE per route, in this per-bucket memo every reader takes its bucket
      # from: the declared-key check, then `checkRoute`. A route that does not name itself is left to
      # `checkRoute`, whose refusal comes first.
      keyChecked =
        c: n: r:
        if !(isAttrs r) || !(isString (r.name or null)) || !(isString (r.producer or null)) then
          r
        else if builtins.removeAttrs r routeKeys != { } then
          refuseUndeclared "${pre}: route into ${at c n}: ${rName r}" routeKeys r
        else
          r;
      itemMemo = mapAttrs (
        c: per:
        mapAttrs (
          n: _:
          imap0 (
            i: r:
            item c n (checkRoute c n (keyChecked c n r))
            // {
              gather = gatherAt c n i;
            }
          ) (rawBucketOf c n)
        ) per
      ) routes;
      itemsOf = c: n: (itemMemo.${c} or { }).${n} or [ ];
      # The checked states of a bucket by state key: a key decodes by lookup, never by a bucket scan.
      indexMemo = mapAttrs (
        c: per:
        mapAttrs (
          n: _:
          listToAttrs (
            map (x: {
              name = x.key;
              value = x;
            }) (itemsOf c n)
          )
        ) per
      ) routes;
      # The checked states of a bucket in its declared order (`assembled`'s), sorted once per bucket and
      # shared: `assembled` reads its routes off it, and the delivery graph walks each bucket in it, so the
      # lowlink run that orders the fill visits a cell's sources as the recursive read does. Each route is
      # checked in list order first, so a malformed route refuses as it did unsorted.
      sortedMemo = mapAttrs (
        c: per:
        mapAttrs (
          n: _:
          let
            xs = itemsOf c n;
          in
          if xs == [ ] || builtins.tail xs == [ ] then
            xs
          else
            builtins.seq (foldl' (a: x: builtins.seq x.r a) true xs) (builtins.sort itemLess xs)
        ) per
      ) routes;
      sortedOf = c: n: (sortedMemo.${c} or { }).${n} or [ ];

      # The `select` shapes a route may carry: "cell", "declared" or { occurrence = { class; id; node; }; }.
      selShapeOk =
        sel:
        sel == "cell"
        || sel == "declared"
        || (
          isAttrs sel
          && attrNames sel == [ "occurrence" ]
          && isAttrs sel.occurrence
          &&
            attrNames sel.occurrence == [
              "class"
              "id"
              "node"
            ]
          && all isString (builtins.attrValues sel.occurrence)
        );
      # ── ONE ROUTE, CHECKED ONCE, IN ITS BUCKET'S MEMO (`itemMemo`) ──
      checkRoute =
        c: n: r:
        let
          where = "route into ${at c n}";
          bad = msg: throw "${pre}: ${where}: ${msg}";
          sel = r.from.select or null;
        in
        if !(isAttrs r) then
          bad "a route must be an attrset { name; producer; site; order; from; recipe; required; }, got ${typeOf r}"
        else if !(isString (r.name or null)) || !(isString (r.producer or null)) then
          bad "a route names itself by `producer` and `name`, both strings"
        else if !(isList (r.order or null)) || !(all (i: isInt i && i >= 0) r.order) then
          bad "${rName r} must carry `order`, its declaration order, as a list of non-negative ints (the resolver supplies it)"
        else if !(isAttrs (r.from or null)) || !(isString (r.from.class or null)) then
          bad "${rName r} must carry `from = { class; node; select; }` or `from = { class; subtree; select; }`"
        else if r.from ? node && r.from ? subtree then
          bad "${rName r} carries both `from.node` and `from.subtree`; a route reads one node or gathers one subtree, never both"
        else if r.from ? subtree && !(isString r.from.subtree && nodes ? ${r.from.subtree}) then
          bad "${rName r} gathers the subtree rooted at ${
            if isString r.from.subtree then "node ${r.from.subtree}" else "a ${typeOf r.from.subtree}"
          }, which is not a node the projection carries"
        else if r.from ? subtree && isAttrs innermost && !(innermost ? ${r.from.subtree}) then
          bad "${rName r} gathers the subtree rooted at node ${r.from.subtree}, which the instance relation was handed no scope for: its entities are unknown, so the route can be classified neither open nor enclosed"
        else if r.from ? subtree && isAttrs innermost && !(innermost ? ${n}) then
          bad "${rName r} gathers into node ${n}, which the instance relation was handed no scope for: its entities are unknown, so the route can be classified neither open nor enclosed"
        else if r.from ? subtree then
          bad "${rName r} gathers the subtree rooted at node ${r.from.subtree}, and the projection carries no containment: `project` was handed no instance relation (`instances`), so no entity graph places one node below another"
        else if !(isString (r.from.node or null)) then
          bad "${rName r} must carry `from = { class; node; select; }` or `from = { class; subtree; select; }`"
        else if !(nodes ? ${r.from.node}) then
          bad "${rName r} selects from node ${r.from.node}, which the projection does not carry"
        else if !(selShapeOk sel) then
          bad "${rName r}: `from.select` is \"cell\" (W1, declared plus received), \"declared\" (W2) or { occurrence = { node; class; id; }; }"
        else if
          !(isAttrs (r.recipe or null))
          || attrNames r.recipe != [ "importsAt" ]
          || !(isList r.recipe.importsAt)
        then
          bad "${rName r}: `recipe` is { importsAt = [ segment ]; }, the M1 family only, in this slice"
        else
          r;

      occIdsOf = n: c: ((projected.occurrenceIds or { }).${n} or { }).${c} or null;
      selKind = r: if isAttrs r.from.select then "occurrence" else r.from.select;
      occKey =
        l:
        toJSON [
          l.node
          l.class
          l.id
        ];
      refKey = r: occKey r.from.select.occurrence;

      # ── DECLARED OCCURRENCES OF A SOURCE CELL, read from the INPUT projection ──
      declaredOf = builtins.mapAttrs (
        n: nc: builtins.mapAttrs (c: _: declaredAt c n nc) (nc.classes or { })
      ) nodes;
      declared = c: n: (declaredOf.${n} or { }).${c} or [ ];
      declaredAt =
        c: n: nc:
        let
          mods = nc.classes.${c};
          ids =
            if occIdsOf n c == null then
              throw "${pre}: source cell ${at c n}: the projection carries no `occurrenceIds.${n}.${c}`: occurrences are `project`'s instance attribution, and a projection without it names none"
            else
              projected.occurrenceIds.${n}.${c};
          checkedIds =
            if !(isList ids) || length ids != length mods || !(all isString ids) then
              throw "${pre}: source cell ${at c n}: occurrenceIds.${c} must be one instance id (a string) per module of classes.${c}"
            else
              ids;
          pairs = imap0 (i: id: {
            inherit id;
            m = elemAt mods i;
          }) checkedIds;
          byId = groupBy (p: p.id) pairs;
        in
        map (id: {
          key = occKey {
            node = n;
            class = c;
            inherit id;
          };
          origin = {
            node = n;
            class = c;
            inherit id;
          };
          group = map (p: p.m) byId.${id};
          # The occurrence's immutable captured bindings: its origin node's projection binding.
          captured = nc.bindings or { };
        }) (uniqueOrdered checkedIds);
      declaredKeys = builtins.mapAttrs (
        n: per:
        builtins.mapAttrs (
          c: os:
          listToAttrs (
            map (x: {
              name = x.key;
              value = x;
            }) os
          )
        ) per
      ) declaredOf;
      declaresKey =
        c: n: k:
        ((declaredKeys.${n} or { }).${c} or { }) ? ${k};

      # ── THE ROUTE GRAPH (precise edges, one description for carriage and analysis) ──
      # A state is a route `r` into (c, n), keyed `toJSON [ c n producer name ]`; an occurrence relay of
      # L walks KEY-SCOPED states (route, L), keyed with L appended (K2): from such a state the walk
      # continues only into the routes that deliver L into the route's source cell, and it does NOT
      # stop at a cell that declares L (K3), since a cycle that carries L there taints it. The graph
      # algorithms (reachability, the cyclic set) are gen-graph's (ADR-0009); keys are decoded back to
      # states lazily, so a walk touches only the buckets it reaches.
      item = c: n: r: {
        key = toJSON [
          c
          n
          r.producer
          r.name
        ];
        inherit c n r;
      };
      tagK =
        k: x:
        x
        // {
          rk = k;
          key = toJSON [
            x.c
            x.n
            x.r.producer
            x.r.name
            k
          ];
        };
      rootKey =
        c: n:
        toJSON [
          "root"
          c
          n
        ];
      graphOver =
        v:
        let
          stateOf =
            key:
            let
              j = builtins.fromJSON key;
              c = elemAt j 0;
              n = elemAt j 1;
            in
            # Arity is the key kind (global 1, root 3, item 4, tagged 5); no other arity-3 key may reach stateOf (occKey is never a node).
            if length j == 3 then
              {
                inherit key;
                root = true;
                c = elemAt j 1;
                n = elemAt j 2;
              }
            else
              let
                x =
                  v.indexMemo.${c}.${n}.${
                    if length j == 5 then
                      toJSON [
                        c
                        n
                        (elemAt j 2)
                        (elemAt j 3)
                      ]
                    else
                      key
                  };
              in
              if length j == 5 then tagK (elemAt j 4) x else x;
          upstream = x: v.itemsOf x.r.from.class x.r.from.node;
          kindOf = x: selKind x.r;
          keysOf = map (x: x.key);
          # The W1 routes upstream of `u`, `u` included: whatever reaches `u`'s target whole.
          w1Succ =
            key:
            let
              x = stateOf key;
            in
            if kindOf x == "cell" then upstream x else [ ];
          w1Closure = u: [ u ] ++ map stateOf (graph.reachableVia w1Succ u.key);
          # Does route `u` deliver occurrence `k` into its target? Read over `u`'s W1 closure.
          deliversK =
            u: k:
            any (
              w: if kindOf w == "occurrence" then refKey w.r == k else declaresKey w.r.from.class w.r.from.node k
            ) (w1Closure u);
          succ =
            x:
            if x ? root then
              v.itemsOf x.c x.n
            else if x ? rk then
              if kindOf x == "declared" then [ ] else map (tagK x.rk) (filter (u: deliversK u x.rk) (upstream x))
            else
              let
                k = kindOf x;
              in
              if k == "declared" then
                [ ]
              else if k == "cell" then
                upstream x
              else
                map (tagK (refKey x.r)) (filter (u: deliversK u (refKey x.r)) (upstream x));
          succK = key: succ (stateOf key);
          # The target's closure as a closed accessor, and its cyclic states (gen-graph `cycles`).
          # One closure per target, shared by the cycle analysis and the carriage's tree test.
          closureMemo = mapAttrs (
            c: per: mapAttrs (n: _: [ (rootKey c n) ] ++ graph.reachableVia succK (rootKey c n)) per
          ) routes;
          closureKeys =
            c: n:
            (closureMemo.${c} or { }).${n} or ([ (rootKey c n) ] ++ graph.reachableVia succK (rootKey c n));
          # Each closure state's successor keys, read once per target and shared by the cycle analysis
          # and the fill's order (a state outside the closure falls back to the accessor).
          edgeMemo = mapAttrs (
            c: per:
            mapAttrs (
              n: _:
              listToAttrs (
                map (k: {
                  name = k;
                  value = keysOf (succK k);
                }) (closureKeys c n)
              )
            ) per
          ) routes;
          edgesIn =
            c: n: k:
            ((edgeMemo.${c} or { }).${n} or { }).${k} or (keysOf (succK k));
          # One gen-graph lowlink run per target (`lowlink { root; }`, the run `cycles` makes): the cyclic set, and
          # the run's dependency order, the fill's order.
          cycleMemo = mapAttrs (
            c: per:
            mapAttrs (
              n: _:
              graph.lowlink { root = rootKey c n; } {
                nodes = closureKeys c n;
                edges = edgesIn c n;
              }
            ) per
          ) routes;
          cycleOf =
            c: n:
            (cycleMemo.${c} or { }).${n} or (graph.lowlink { root = rootKey c n; } {
              nodes = closureKeys c n;
              edges = edgesIn c n;
            });
          cyclicKeys = c: n: (cycleOf c n).cyclic;
          hasCycle = c: n: cyclicKeys c n != [ ];
        in
        {
          inherit
            stateOf
            kindOf
            keysOf
            succK
            deliversK
            closureKeys
            edgesIn
            cycleOf
            cyclicKeys
            hasCycle
            ;
        };
      checked = graphOver {
        itemsOf = sortedOf;
        inherit indexMemo;
      };
      inherit (checked)
        stateOf
        kindOf
        keysOf
        succK
        deliversK
        closureKeys
        edgesIn
        cycleOf
        cyclicKeys
        hasCycle
        ;
      # The WELL-FORMED view, for diagnostics only: a route whose own check refuses is not a state, so a
      # malformed route hides no cycle and no diagnostic field throws (`refusing`'s tryEval, per route).
      okMemo = mapAttrs (
        c: per:
        mapAttrs (
          n: _:
          let
            t = tryEval (itemsOf c n);
            whole = tryEval (foldl' (acc: x: builtins.seq x.r acc) true t.value);
          in
          if !t.success then
            {
              all = false;
              xs = [ ];
            }
          else if whole.success then
            {
              all = true;
              xs = t.value;
            }
          else
            {
              all = false;
              xs = filter (x: (tryEval (builtins.seq x.r true)).success) t.value;
            }
        ) per
      ) routes;
      okOf =
        c: n:
        (okMemo.${c} or { }).${n} or {
          all = true;
          xs = [ ];
        };
      okItemsOf = c: n: (okOf c n).xs;
      okIndexMemo = mapAttrs (
        c: per:
        mapAttrs (
          n: _:
          if (okOf c n).all then
            indexMemo.${c}.${n}
          else
            listToAttrs (
              map (x: {
                name = x.key;
                value = x;
              }) (okItemsOf c n)
            )
        ) per
      ) routes;
      # One tryEval over every route check: on a table that holds no malformed route (the success path) the
      # diagnostics read the delivery graph itself, and no per-bucket view is built.
      allChecked =
        (tryEval (
          foldl' (
            acc: c:
            foldl' (acc': n: foldl' (a: x: builtins.seq x.r a) acc' (itemsOf c n)) acc (attrNames routes.${c})
          ) true (attrNames routes)
        )).success;
      wellFormed =
        if allChecked then
          checked
        else
          graphOver {
            itemsOf = okItemsOf;
            indexMemo = okIndexMemo;
          };
      showState = x: "${rName x.r} into ${at x.c x.n}${if x ? rk then " (carrying ${x.rk})" else ""}";
      cyclicIn = c: n: map (k: showState (stateOf k)) (cyclicKeys c n);

      # ── THE ASSEMBLED BUCKET (D4 per R, then the declared order; a tie refuses) ──
      assembled =
        c: n:
        let
          byR = groupBy (
            x:
            toJSON [
              x.r.producer
              x.r.name
            ]
          ) (itemsOf c n);
          dups = filter (k: length byR.${k} > 1) (attrNames byR);
          xs = sortedOf c n;
          sorted = map (x: x.r) xs;
          ties =
            if length xs < 2 then
              [ ]
            else
              filter (
                i:
                let
                  a = elemAt xs i;
                  b = elemAt xs (i + 1);
                in
                a.r.order == b.r.order && !(sameGather a b)
              ) (genList (i: i) (length xs - 1));
          # P3: an identifier a subtree route derives (`<name>@<node>`) says so in a duplicate refusal.
          derivedOf = d: filter (x: x.gather != null) d;
          derivedNote =
            d:
            concatStringsSep "" (
              map (
                x:
                "; ${rName x.r} is the identifier subtree route ${x.gather.route} derives for its cell at node ${x.gather.node}"
              ) (derivedOf d)
            );
        in
        if dups != [ ] then
          let
            d = byR.${head dups};
            ds = map (x: x.r) d;
          in
          throw "${pre}: target ${at c n}: duplicate route ${rName (head ds)} (${toString (length d)} declarations: ${sitesOf ds}${derivedNote d})"
        else if ties != [ ] then
          let
            i = head ties;
            a = elemAt sorted i;
            b = elemAt sorted (i + 1);
          in
          throw "${pre}: target ${at c n}: routes ${rName a} and ${rName b} share declaration order ${toJSON a.order}; a structural tie is refused (${
            sitesOf [
              a
              b
            ]
          })"
        else
          sorted;

      # ── PLACEMENT (D1): a finite list of structural segments, concatenation only ──
      resolveSegment =
        env: r: s:
        let
          bad = msg: throw "${pre}: route ${rName r}: placement segment ${msg}";
          walk =
            what: v: p:
            foldl' (
              acc: k: if isAttrs acc && acc ? ${k} then acc.${k} else bad "${what} has no field '${k}'"
            ) v p;
          final = what: v: if isString v then v else bad "${what} is a ${typeOf v}, not a string";
          one =
            src: n: p:
            if !(env.${src} ? ${n}) then
              bad "{ ${src} = \"${n}\"; }: the ${src} bindings have no '${n}'${
                if src == "dest" then " at target ${at env.dest.class env.dest.name}" else ""
              }"
            else
              final "{ ${src} = \"${n}\"; }" (walk "{ ${src} = \"${n}\"; }" env.${src}.${n} p);
          keysOk = ks: builtins.all (k: builtins.elem k ks);
        in
        if isString s then
          s
        else if isFunction s then
          bad "is a function; a placement is structural (no function, conditional or default segment in this slice)"
        else if !(isAttrs s) then
          bad "is a ${typeOf s}; a segment is a string or one of { captured | scope | dest | ref = <name>; path ? [ ]; }"
        else
          let
            ks = attrNames s;
            src = filter (
              k:
              builtins.elem k [
                "captured"
                "scope"
                "dest"
                "ref"
              ]
            ) ks;
            p = s.path or [ ];
          in
          if
            length src != 1
            || !(keysOk ([
              (head src)
              "path"
            ]) ks)
            || !(isString s.${head src})
            || !(isList p)
            || !(all isString p)
          then
            bad "${toJSON ks} is not one of { captured | scope | dest | ref = <name>; path ? [ <name> ]; } (no conditional or default segment in this slice)"
          else if head src == "ref" then
            let
              n = s.ref;
              inC = env.captured ? ${n};
              inS = env.scope ? ${n};
            in
            if inC && inS then
              bad "{ ref = \"${n}\"; } is ambiguous: both the captured and the scope bindings bind '${n}'; address it explicitly"
            else if inC then
              one "captured" n p
            else if inS then
              one "scope" n p
            else
              bad "{ ref = \"${n}\"; }: neither the captured nor the scope bindings bind '${n}'"
          else
            one (head src) s.${head src} p;
      pathOf =
        c: n: r: occ:
        let
          env = {
            captured = occ.captured;
            scope = nodes.${r.from.node}.bindings or { };
            dest = {
              name = n;
              class = c;
            };
          };
        in
        map (resolveSegment env r) r.recipe.importsAt;

      # ── CARRIAGE (an acyclic closure only: an affected target refuses before it gets here) ──
      receivedMemo = mapAttrs (c: per: mapAttrs (n: _: receivedAt c n) per) routes;
      received = c: n: (receivedMemo.${c} or { }).${n} or [ ];
      # The selected set of one route at its source cell, in the cell's order: each occurrence with
      # the placement `sub` it already carries in that cell. A W1 adapter embeds the cell AS IT IS
      # REALIZED THERE, so a received occurrence keeps its arrival chunks below the route's own; a
      # declared occurrence and an occurrence relay are placed afresh (placement is destination
      # metadata, never identity).
      selected =
        c: n: r:
        let
          fc = r.from.class;
          fn = r.from.node;
          k = selKind r;
          fresh = map (occ: {
            inherit occ;
            sub = [ ];
          });
        in
        if k == "declared" then
          fresh (declared fc fn)
        else if k == "cell" then
          map (d: {
            inherit (d) occ;
            sub = d.chunks;
          }) (received fc fn)
          ++ fresh (declared fc fn)
        else
          let
            key = refKey r;
            got = selMemo.${c}.${n}.${"${r.producer}\n${r.name}"};
          in
          if declaresKey fc fn key then
            fresh [ (declOcc fc fn key) ]
          else if got == null then
            throw "${pre}: route ${rName r}: selects occurrence ${key}, which source cell ${at fc fn} neither declares nor receives"
          else
            fresh [ got.occ ];
      # An arrival's placement is a list of CHUNKS, one per hop from the target down, each the hop's
      # route and its resolved path: the route's own, then what the occurrence carried in the embedded
      # cell. An empty path adds no structure (content at a cell's root lands where the cell is
      # embedded), so it is no chunk.
      chunk = c: n: r: occ: {
        route = toJSON [
          c
          n
          r.producer
          r.name
        ];
        path = pathOf c n r occ;
      };
      place = c: n: r: occ: sub: {
        inherit occ r;
        chunks = filter (h: h.path != [ ]) ([ (chunk c n r occ) ] ++ sub);
      };
      arrivals =
        c: n: rs:
        concatMap (r: map (x: place c n r x.occ x.sub) (selected c n r)) rs;
      pathsOf = a: map (h: h.path) a.chunks;
      showPath = a: concatStringsSep "." (builtins.concatLists (pathsOf a));
      # Occurrence-once (T2) after placement consistency (A11): one D at one target at two resolved
      # placements refuses by name; otherwise the first arrival in the declared order stands.
      settle =
        c: n: as:
        let
          byD = groupBy (a: a.occ.key) as;
          conflict = filter (k: length (uniqueOrdered (map (a: toJSON (pathsOf a)) byD.${k})) > 1) (
            attrNames byD
          );
          keys = uniqueOrdered (map (a: a.occ.key) as);
        in
        if conflict != [ ] then
          let
            k = head conflict;
            as' = byD.${k};
          in
          throw "${pre}: occurrence ${k} arrives at target ${at c n} at ${
            toString (length (uniqueOrdered (map (a: toJSON (pathsOf a)) as')))
          } paths (${concatStringsSep ", " (uniqueOrdered (map showPath as'))}; routes ${
            concatStringsSep ", " (map (a: rName a.r) as')
          })"
        else
          map (k: head byD.${k}) keys;
      receivedAt = c: n: settle c n (arrivals c n (assembled c n));
      # ── KEY-SCOPED CARRIAGE (K2): one occurrence's arrival at (c, n), computed only through the
      # routes that deliver it, never by forcing a W1 source cell's whole received set ──
      declOcc =
        fc: fn: k:
        ((declaredKeys.${fn}).${fc}).${k};
      arrK =
        c: n: r: k:
        let
          fc = r.from.class;
          fn = r.from.node;
          kd = selKind r;
          viaSource =
            keepSub:
            if declaresKey fc fn k then
              [ (place c n r (declOcc fc fn k) [ ]) ]
            else
              let
                # An occurrence hop selects `refKey r` = k: its route's own entry. A W1 hop carries any key.
                d = if keepSub then receivedDK fc fn k else selMemo.${c}.${n}.${"${r.producer}\n${r.name}"};
              in
              if d == null then [ ] else [ (place c n r d.occ (if keepSub then d.chunks else [ ])) ];
        in
        if kd == "declared" then
          (if declaresKey fc fn k then [ (place c n r (declOcc fc fn k) [ ]) ] else [ ])
        else if kd == "cell" then
          viaSource true
        else if refKey r != k then
          [ ]
        else
          viaSource false;
      # One entry per occurrence route, in its holding cell's bucket memo (`itemMemo`'s shape, keyed as
      # `assembled` names a route): the arrival it selects at its source cell. A relay of relays then
      # shares each arrival as the cell carriage does. It is read inline at each site, never through a
      # wrapper, which would add a frame per hop to the walk; a W1 hop's key walk is not held here.
      selMemo = mapAttrs (
        c: per:
        mapAttrs (
          n: _:
          listToAttrs (
            concatMap (
              x:
              if selKind x.r == "occurrence" then
                [
                  {
                    name = "${x.r.producer}\n${x.r.name}";
                    value = receivedDK x.r.from.class x.r.from.node (refKey x.r);
                  }
                ]
              else
                [ ]
            ) (itemsOf c n)
          )
        ) per
      ) routes;
      receivedDK =
        c: n: k:
        let
          rs = filter (r: deliversK (item c n r) k) (assembled c n);
          as = concatMap (r: arrK c n r k) rs;
        in
        if as == [ ] then null else head (settle c n as);

      # ── SHARED CARRIAGE (a tree-shaped, statically placed closure) ──
      # When no two states of a target's closure select from one cell, no occurrence has two arrival
      # paths into any cell of it, so every `settle` there is the identity; when no route places its
      # occurrences apart (`placesApart`), one route's chunk is the same for every occurrence it carries. Then
      # a cell's received set is carried as ITEMS: a chunkless occurrence, or one (route, path) head
      # whose body is its source's items, held by reference. A W1 hop costs its own routes and declared
      # occurrences, never its source's received set again. The probe forces exactly what `received`'s
      # settles force (buckets, declared sets, the placement of each route that carries something);
      # any refusal there sends the read to `received`, which raises it in its own order.
      # One attribute per closure state, named by its source cell: fewer names than states is two states
      # selecting from one cell. A name collision can only read a tree as shared, which falls back.
      # The closure's states, decoded once per target and shared by the tree test's two counts and the fill.
      statesMemo = mapAttrs (
        c: per: mapAttrs (n: _: map stateOf (builtins.tail (closureKeys c n))) per
      ) routes;
      statesOf = c: n: (statesMemo.${c} or { }).${n} or (map stateOf (builtins.tail (closureKeys c n)));
      sourcesOf =
        states:
        listToAttrs (
          map (x: {
            name = "${x.r.from.class}\n${x.r.from.node}";
            value = null;
          }) states
        );
      treeShaped =
        states: sources:
        length (attrNames sources) == length states
        # Only on a collision: states that are twins in one holding cell count once, so a twin merge (one
        # source cell selected alike by two routes of a bucket) reads as a tree.
        || (
          let
            fs = map (x: {
              name = "${x.c}\n${x.n}\n${twinSig x.r}\n${x.rk or ""}";
              value = "${x.r.from.class}\n${x.r.from.node}";
            }) states;
            vs = builtins.attrValues (listToAttrs fs);
          in
          length (
            attrNames (
              listToAttrs (
                map (v: {
                  name = v;
                  value = null;
                }) vs
              )
            )
          ) == length vs
        );
      # A route's twin signature: its source cell, its select kind and, for an occurrence route, the key.
      twinSig =
        r:
        "${r.from.class}\n${r.from.node}\n${selKind r}\n${
          if selKind r == "occurrence" then refKey r else ""
        }";
      # Placement reads an occurrence only through `captured`, its origin's bindings, and only a W1 route
      # carries occurrences of more than one origin: a W1 route that reads `captured` (or a `ref` that may
      # resolve there) places its occurrences apart; every other route has one path for all it carries.
      placesApart =
        r:
        selKind r == "cell"
        && (
          let
            t = tryEval (any (s: isAttrs s && (s ? captured || s ? ref)) r.recipe.importsAt);
          in
          !t.success || t.value
        );
      # The twin index, a per-bucket memo beside `itemMemo` and `indexMemo`: the bucket's routes grouped by
      # `twinSig` in declared order, and each group of two or more named by its first in the assembled order
      # (a singleton group holds null). `itemsAt` reads it only in a bucket of two or more routes, so a class
      # whose buckets each hold one route never forces it, and a bucket without twins never sorts.
      twinMemo = mapAttrs (
        c: per:
        mapAttrs (
          n: _:
          mapAttrs (_: g: if builtins.tail g == [ ] then null else (head (builtins.sort itemLess g)).r) (
            groupBy (x: twinSig x.r) (itemsOf c n)
          )
        ) per
      ) routes;
      itemsMemo = mapAttrs (c: per: mapAttrs (n: _: itemsAt c n) per) routes;
      itemsOfCell = c: n: (itemsMemo.${c} or { }).${n} or [ ];
      # A route with an empty placement adds no chunk, so its source's items stand at this level: the
      # level is read in one ordered pass, a local `genericClosure` loop over an explicit stack (the
      # construction gen-graph's `preorder.nix` uses internally; a list walk, not ordering), run only on
      # a list that holds a splice, never by copying a source's items into each cell that embeds it.
      flatten =
        its:
        if any (it: it ? splice) its then
          let
            # An explicit-stack pre-order walk: one closure element per step, the stack a cons list of
            # { cs; i; } cursors, each step's item kept unless it is a splice.
            step =
              st:
              if st.stk == null then
                [ ]
              else if st.stk.i >= length st.stk.cs then
                [
                  {
                    key = st.key + 1;
                    stk = st.stk.t;
                    out = null;
                  }
                ]
              else
                let
                  it = elemAt st.stk.cs st.stk.i;
                  rest = st.stk // {
                    i = st.stk.i + 1;
                  };
                in
                [
                  (
                    if it ? splice then
                      {
                        key = st.key + 1;
                        stk = {
                          cs = itemsOfCell it.c it.n;
                          i = 0;
                          t = rest;
                        };
                        out = null;
                      }
                    else
                      {
                        key = st.key + 1;
                        stk = rest;
                        out = it;
                      }
                  )
                ];
          in
          concatMap (st: if st.out == null then [ ] else [ st.out ]) (
            builtins.genericClosure {
              startSet = [
                {
                  key = 0;
                  stk = {
                    cs = its;
                    i = 0;
                    t = null;
                  };
                  out = null;
                }
              ];
              operator = step;
            }
          )
        else
          its;
      # Twins: two routes of one bucket with one `twinSig` select the same occurrences with the same
      # sub-chunks. The first in the assembled order carries them; each later twin that carries something
      # contributes one check item (`chk`): the probe forces it, and every reader of an item's occurrence
      # drops it. Its placement must resolve the first's path, and neither may place apart, or the read
      # falls back to `received`, which refuses in its own order. The bucket-width test is an operator over
      # a direct call, `tail rs != [ ]`, never `length rs < 2`, whose primop arguments allocate per route.
      itemsAt =
        c: n:
        let
          rs = assembled c n;
        in
        concatMap (
          r:
          let
            k = selKind r;
            fc = r.from.class;
            fn = r.from.node;
            # A W1 route selects its source's received items, then its declared occurrences (`selected`).
            # The source's items are read only where its probe holds: a source whose probe fails (its item
            # list may itself throw) stands as one placeholder, so the route still carries something and
            # this cell's probe fails through it, and no read here forces a thrown list a second time. The
            # probe's outcome is data, so on an evaluator that re-runs a thrown thunk each time it is forced
            # (Lix) a failing foot is not re-entered once per cell above it.
            up =
              if k != "cell" then
                [ ]
              else if probeOk fc fn then
                itemsOfCell fc fn
              else
                [ { failed = true; } ];
            own =
              if k == "occurrence" then
                map (x: { inherit (x) occ; }) (selected c n r)
              else
                map (occ: { inherit occ; }) (declared fc fn);
          in
          if up == [ ] && own == [ ] then
            [ ]
          else if
            builtins.tail rs != [ ]
            && twinMemo.${c}.${n}.${twinSig r} != null
            && (
              twinMemo.${c}.${n}.${twinSig r}.producer != r.producer
              || twinMemo.${c}.${n}.${twinSig r}.name != r.name
            )
          then
            [
              {
                chk =
                  let
                    r0 = twinMemo.${c}.${n}.${twinSig r};
                    a = if k == "cell" then { captured = { }; } else (head own).occ;
                  in
                  if placesApart r || placesApart r0 then
                    throw "${pre}: shared carriage: twin ${rName r} places its occurrences apart"
                  else if pathOf c n r a == pathOf c n r0 a then
                    null
                  else
                    throw "${pre}: shared carriage: twin ${rName r} resolves another path than ${rName r0}";
              }
            ]
          else if r.recipe.importsAt == [ ] then
            (
              if up == [ ] then
                [ ]
              else
                [
                  {
                    splice = true;
                    c = fc;
                    n = fn;
                  }
                ]
            )
            ++ own
          else if placesApart r then
            # Read only where the route carries something, as `received`'s settle reads the placement.
            throw "${pre}: shared carriage: route ${rName r} places its occurrences apart"
          else
            [
              {
                h = true;
                path = pathOf c n r (if k == "cell" then { captured = { }; } else (head own).occ);
                body = up ++ own;
                inherit own;
                src =
                  if up == [ ] then
                    null
                  else
                    {
                      c = fc;
                      n = fn;
                    };
              }
            ]
        ) rs;
      # The probe, once per cell: this cell's own reads (its bucket, each carrying route's placement, the
      # keys of what it selects afresh), then the probe of every cell whose items it holds.
      probeMemo = mapAttrs (c: per: mapAttrs (n: _: probeAt c n) per) routes;
      probeOk = c: n: (probeMemo.${c} or { }).${n} or true;
      probeAt =
        c: n:
        let
          its = itemsOfCell c n;
          local = map (
            it:
            if it ? splice then
              null
            else if it ? h then
              [
                it.path
                (map (o: o.occ.key) it.own)
              ]
            else if it ? chk then
              it.chk
            else
              it.occ.key
          ) its;
          srcs = concatMap (
            it:
            if it ? splice then
              [ it ]
            else if it ? h && it.src != null then
              [ it.src ]
            else
              [ ]
          ) its;
        in
        (tryEval (builtins.deepSeq local true)).success && all (x: probeOk x.c x.n) srcs;
      sharedOk =
        c: n:
        let
          states = statesMemo.${c}.${n};
        in
        (treeShaped states (sourcesOf states) || flatPlaced c n) && probed c n;
      # ── THE SOURCE-FIRST FILL (gen-graph `coneRank`'s warming driver) ──
      # Each carriage memo above is a demand recursion: a cell's entry forces its sources' entries while it
      # is itself being evaluated, one evaluator frame chain per hop. `fill` forces them sources first, one
      # entry per `foldl'` step, so each entry finds its sources already forced and the read costs constant
      # stack in relay depth. A step forces only what the read forces: a W1 state its source's cell entry
      # (`cellStep`), an occurrence state its `selMemo` entry, a W1 state carrying a key nothing (its walk is
      # not held), a declared state nothing. A step is forced bare. The probe's entries are data (`probeOk`
      # is total, and no item list is read through a failed probe), so a failing entry is never re-forced;
      # `received`'s first refusing entry ends the read with its refusal, the one the recursive read raises.
      fill =
        cellStep: c: n:
        foldl' (
          acc: x:
          let
            kd = kindOf x;
          in
          if kd == "declared" then
            acc
          else if kd == "occurrence" then
            (
              if declaresKey x.r.from.class x.r.from.node (refKey x.r) then
                acc
              else
                builtins.seq selMemo.${x.c}.${x.n}.${"${x.r.producer}\n${x.r.name}"} acc
            )
          else if x ? rk then
            acc
          else
            builtins.seq (cellStep x.r.from.class x.r.from.node) acc
        ) true (fillOrder c n);
      # Sources first: the closure's states in the `order` of gen-graph's rooted lowlink run, the run
      # `cyclicKeys` already makes (`cycleOf`). On an acyclic closure every component is one state, and
      # `order` puts a state after every state it reaches, so each finds its sources already forced. The
      # run starts at the target and visits each state's sources in the bucket's declared order
      # (`sortedOf`), so the first refusing entry is the one the recursive read reaches first. Only an
      # acyclic closure is read here.
      # The run starts at the target's root, which every other state is reached from, so the root comes
      # last and is dropped; each key is read off the states the tree test decoded.
      fillOrder =
        c: n:
        let
          ks = (cycleOf c n).order;
          sx = listToAttrs (
            map (x: {
              name = x.key;
              value = x;
            }) (statesOf c n)
          );
        in
        map (k: sx.${k}) (builtins.genList (builtins.elemAt ks) (length ks - 1));
      probed = c: n: builtins.seq (fill probeOk c n) (probeOk c n);
      receivedFilled = c: n: builtins.seq (fill received c n) (received c n);
      # Every state of the closure places at importsAt [ ]: every arrival's chunk list is empty, so settle's
      # conflict filter is vacuous and settle is first occurrence by key, which levelItems performs.
      flatPlaced =
        c: n:
        all (
          k:
          let
            t = tryEval ((stateOf k).r.recipe.importsAt == [ ]);
          in
          t.success && t.value
        ) (builtins.tail (closureKeys c n));
      # The splice DAG in pre-order, each spliced cell expanded once (a revisit's items all stood earlier).
      flattenDag =
        its:
        filter (it: !(it ? splice) && !(it ? chk)) (
          (graph.expandPreorder { } {
            roots = its;
            key = it: if it ? splice then "${it.c}\n${it.n}" else null;
            edges = it: if it ? splice then itemsOfCell it.c it.n else [ ];
          }).nodes
        );
      innerItems =
        its:
        concatMap (
          it:
          if it ? h then
            [
              (setAttrByPath it.path (_: {
                imports = innerItems it.body;
              }))
            ]
          else if it ? chk then
            [ ]
          else
            it.occ.group
        ) (flatten its);
      levelItems =
        returned: its0:
        let
          its =
            if returned == null then
              flatten its0
            else
              filter (it: !(it ? occ && returned it.occ)) (flatten its0);
          tag =
            it:
            if it ? h then
              "p" + toJSON it.path
            else if it ? chk then
              "c"
            else
              "o" + it.occ.key;
          tags = uniqueOrdered (map tag its);
          byT = groupBy tag its;
        in
        concatMap (
          tg:
          let
            g = byT.${tg};
            d0 = head g;
          in
          if d0 ? h then
            [
              (setAttrByPath d0.path (_: {
                imports = concatMap (it: innerItems it.body) g;
              }))
            ]
          else if d0 ? chk then
            [ ]
          else
            d0.occ.group
        ) tags;

      # ── EMISSION (a″) ──
      # At the realized TARGET's own level, arm (a): one function-form module per resolved path, at
      # the position of the first occurrence there, holding everything placed below that path. Below
      # it, ONE function-form module per ROUTE at its inner path, holding that route's occurrences in
      # the cell's order (each group verbatim and contiguous), routes in their declaration order: den
      # v1's M1 arm, one module per forward. A declared occurrence's group enters verbatim.
      emitLevel =
        tagOf: ds:
        let
          tag = d: if d.chunks == [ ] then "o" + d.occ.key else tagOf (head d.chunks);
          tags = uniqueOrdered (map tag ds);
          byT = groupBy tag ds;
        in
        concatMap (
          tg:
          let
            its = byT.${tg};
            d0 = head its;
          in
          if d0.chunks == [ ] then
            d0.occ.group
          else
            [
              (setAttrByPath (head d0.chunks).path (_: {
                imports = inner (map (d: d // { chunks = builtins.tail d.chunks; }) its);
              }))
            ]
        ) tags;
      inner = emitLevel (
        h:
        "r"
        + toJSON [
          h.route
          h.path
        ]
      );
      level = emitLevel (h: "p" + toJSON h.path);

      # ── PATH-CARRYING MERGE POINTS ──
      # A context is the sequence of non-empty resolved paths from the target down, hash-consed by gen-identity,
      # the one minting authority (ADR-0034): the root is minted over the label set [ "root" ], and entering a
      # head mints (parent context, the head's path), one fixed-size preimage per hop. The two label sets
      # differ, so the root never collides with a minted hop. The arm sits under one binding, `ctxArm`: each
      # binding of this per-call `let` costs one thunk per `forward` call.
      # Frames are keyed by (cell, context) on a splice and by (key, context) on an occurrence; every other item
      # is unkeyed. A head's body is a splice of its source at the head's context, then its own occurrences.
      ctxArm =
        let
          ctxRoot = identity.hashIdentity "forward-ctx" [ "root" ] (_: true);
          ctxMint =
            ctx: p:
            identity.hashIdentity "forward-ctx" [
              "parent"
              "path"
            ] (l: if l == "parent" then ctx else p);
          ctxFrames =
            pre: ctx: its:
            genList (i: {
              it = elemAt its i;
              inherit ctx;
              site = "${pre}\n${toString i}";
            }) (length its);
          ctxKey =
            f:
            if f.it ? splice then
              "s\n${f.it.c}\n${f.it.n}\n${f.ctx}"
            else if f.it ? occ then
              "o\n${f.it.occ.key}\n${f.ctx}"
            else
              null;
          ctxKids =
            f:
            let
              it = f.it;
            in
            if it ? splice then
              ctxFrames (ctxKey f) f.ctx (itemsOfCell it.c it.n)
            else if it ? h then
              let
                ctx' = ctxMint f.ctx it.path;
              in
              (
                if it.src == null then
                  [ ]
                else
                  [
                    {
                      it = {
                        splice = true;
                        inherit (it.src) c n;
                      };
                      ctx = ctx';
                      site = "${f.site}\nb";
                    }
                  ]
              )
              ++ ctxFrames "${f.site}\no" ctx' it.own
            else
              [ ];
          # One pre-order walk: each (cell, context) expanded once, each (key, context) visited once. The conflict
          # test (settle's, lifted to contexts): every key stands at exactly one context, else `received` decides.
          ctxWalk =
            its:
            let
              nodes =
                (graph.expandPreorder { } {
                  roots = ctxFrames "root" ctxRoot its;
                  key = ctxKey;
                  edges = ctxKids;
                }).nodes;
              occs = filter (f: f.it ? occ) nodes;
              ctxOfKey = listToAttrs (
                map (f: {
                  name = f.it.occ.key;
                  value = f.ctx;
                }) occs
              );
            in
            {
              ok = all (f: ctxOfKey.${f.it.occ.key} == f.ctx) occs;
              first = listToAttrs (
                map (f: {
                  name = f.site;
                  value = null;
                }) (filter (f: f.it ? splice || f.it ? occ) nodes)
              );
              inherit its;
            };
          # Emission keeps the nesting: a keyed site emits only where it was first in the walk's pre-order.
          ctxLive = w: f: !(f.it ? splice || f.it ? occ) || w.first ? ${f.site};
          ctxFlat =
            w: fs:
            concatMap (
              f:
              if !(ctxLive w f) then
                [ ]
              else if f.it ? splice then
                ctxFlat w (ctxKids f)
              else
                [ f ]
            ) fs;
          ctxInner =
            w: fs:
            concatMap (
              f:
              if f.it ? h then
                [
                  (setAttrByPath f.it.path (_: {
                    imports = ctxInner w (ctxKids f);
                  }))
                ]
              else if f.it ? chk then
                [ ]
              else
                f.it.occ.group
            ) (ctxFlat w fs);
          # The target's own level groups heads by path, as `levelItems` does.
          ctxLevel =
            returned: w:
            let
              fs0 = ctxFlat w (ctxFrames "root" ctxRoot w.its);
              fs = if returned == null then fs0 else filter (f: !(f.it ? occ && returned f.it.occ)) fs0;
              tag =
                f:
                if f.it ? h then
                  "p" + toJSON f.it.path
                else if f.it ? chk then
                  "c"
                else
                  "o" + f.it.occ.key;
              tags = uniqueOrdered (map tag fs);
              byT = groupBy tag fs;
            in
            concatMap (
              tg:
              let
                g = byT.${tg};
                d0 = head g;
              in
              if d0.it ? h then
                [
                  (setAttrByPath d0.it.path (_: {
                    imports = concatMap (f: ctxInner w (ctxKids f)) g;
                  }))
                ]
              else if d0.it ? chk then
                [ ]
              else
                d0.it.occ.group
            ) tags;
        in
        {
          inherit ctxWalk ctxLevel;
        };

      # ── THE TARGET'S WRAPPER BODY ──
      # A target with a terminal keeps its declared occurrences at its own level, so one a route brings back
      # to that level is the same delivery (occurrence-once, T2) and adds nothing: `returned` names it, and
      # is null where the target is no source of its own closure. The drop is at the target's emission, never
      # in `received`: a relay of the target still carries the occurrence at its received position.
      forwardedModules =
        c: n:
        if hasCycle c n then
          throw "${pre}: target ${at c n} is affected by a forwarding cycle: ${concatStringsSep "; " (cyclicIn c n)} lie on a cycle, and the target receives what they carry"
        else
          let
            states = statesMemo.${c}.${n};
            sources = sourcesOf states;
            returned =
              if terminals ? ${c} && sources ? "${c}\n${n}" then
                occ: occ.origin.class == c && occ.origin.node == n
              else
                null;
            byReceived = level (
              if returned == null then
                receivedFilled c n
              else
                filter (d: !(d.chunks == [ ] && returned d.occ)) (receivedFilled c n)
            );
          in
          if treeShaped states sources then
            (if probed c n then levelItems returned (itemsOfCell c n) else byReceived)
          else if flatPlaced c n && probed c n then
            levelItems returned (flattenDag (itemsOfCell c n))
          else if probed c n then
            (
              let
                w = ctxArm.ctxWalk (itemsOfCell c n);
              in
              if w.ok then ctxArm.ctxLevel returned w else byReceived
            )
          else
            byReceived;
      wrapper = c: n: _: { imports = forwardedModules c n; };

      # ── C2: CONSUMED CONTENT OF A CELL WITH NO TERMINAL ──
      # The consumption table reads each RAW route's `from` and `select` through total accessors, never
      # a route check, so a fault in a sibling's bucket reaches no stripping read. A route whose source
      # is not a carried (class, node) with a well-formed `select` consumes nothing: it is UNPLACED
      # (key ""), and its own check runs only in a stripping that leaves declared content.
      rawKind =
        r:
        let
          sel = r.from.select or null;
        in
        if !(selShapeOk sel) then
          null
        else if isAttrs sel then
          "occurrence"
        else
          sel;
      rawFromKey =
        r:
        let
          fc = r.from.class or null;
          fn = r.from.node or null;
        in
        if isString fc && isString fn && nodes ? ${fn} && rawKind r != null then
          toJSON [
            fc
            fn
          ]
        else
          "";
      rawRoutesOf =
        c: n:
        let
          b = routes.${c}.${n};
        in
        if isList b then b else [ ];
      consumedBy = groupBy rawFromKey (
        concatMap (c: concatMap (rawRoutesOf c) (attrNames routes.${c})) (attrNames routes)
      );
      # Forced only by a stripping that leaves declared content: each unplaced route's own check, from the
      # memo, in bucket order (a bucket that is not a list refuses by its own text).
      unplacedChecked = foldl' (
        acc: c:
        foldl' (
          acc': n:
          let
            b = routes.${c}.${n};
          in
          if !(isList b) then
            builtins.seq (rawBucketOf c n) acc'
          else
            foldl' (
              acc2: i:
              if rawFromKey (elemAt b i) == "" then builtins.seq (elemAt (itemsOf c n) i).r acc2 else acc2
            ) acc' (genList (i: i) (length b))
        ) acc (attrNames routes.${c})
      ) null (attrNames routes);
      consumed =
        c: n:
        let
          xs =
            consumedBy.${
              toJSON [
                c
                n
              ]
            } or [ ];
        in
        {
          w1 = any (x: rawKind x == "cell") xs;
          allDeclared = any (
            x:
            builtins.elem (rawKind x) [
              "cell"
              "declared"
            ]
          ) xs;
          keys = listToAttrs (
            map (x: {
              name = refKey x;
              value = true;
            }) (filter (x: rawKind x == "occurrence") xs)
          );
        };
      # Every key delivered into (c, n), structurally: over the cells whose content reaches it whole.
      cellKey =
        c: n:
        toJSON [
          c
          n
        ];
      cellsWhole =
        key:
        let
          j = builtins.fromJSON key;
          cc = elemAt j 0;
          nn = elemAt j 1;
        in
        concatMap (
          x: if selKind x.r == "cell" then [ { key = cellKey x.r.from.class x.r.from.node; } ] else [ ]
        ) (itemsOf cc nn);
      keysInto =
        c: n:
        concatMap (
          ck:
          let
            j = builtins.fromJSON ck;
            cc = elemAt j 0;
            nn = elemAt j 1;
          in
          concatMap (
            x:
            if selKind x.r == "occurrence" then
              [ (refKey x.r) ]
            else
              map (o: o.key) (declared x.r.from.class x.r.from.node)
          ) (itemsOf cc nn)
        ) ([ (cellKey c n) ] ++ graph.reachableVia cellsWhole (cellKey c n));
      leftover =
        c: n:
        let
          u = consumed c n;
        in
        if u.w1 then [ ] else filter (k: !(u.keys ? ${k})) (uniqueOrdered (keysInto c n));
      strippedOwn =
        c: n: nc:
        let
          mods = nc.classes.${c};
          u = consumed c n;
          ids = occIdsOf n c;
          keep =
            i:
            !(
              u.allDeclared
              || u.keys
                ? ${
                  occKey {
                    node = n;
                    class = c;
                    id = elemAt ids i;
                  }
                }
            );
          idx = filter keep (genList (i: i) (length mods));
          pick = xs: map (elemAt xs) idx;
        in
        if
          (
            consumedBy
              ? ${
                toJSON [
                  c
                  n
                ]
              }
          ) == false
        then
          (if mods == [ ] then null else builtins.seq unplacedChecked null)
        else
          builtins.seq (declared c n) {
            classes = if idx == [ ] then [ ] else builtins.seq unplacedChecked (pick mods);
            elementIds = if nc ? elementIds && nc.elementIds ? ${c} then pick nc.elementIds.${c} else null;
            occurrenceIds = pick ids;
          };

      # ── THE TRANSFORMED PROJECTION ──
      # Per node: its entry, and its `occurrenceIds` row (the projection's top-level field).
      perNode = mapAttrs (
        n: nc:
        let
          targetClasses = filter (c: isAttrs routes.${c} && routes.${c} ? ${n}) (attrNames routes);
          own = nc.classes or { };
          classNames = uniqueOrdered (attrNames own ++ targetClasses);
          cellOf =
            c:
            let
              # Read off the RAW bucket: a subtree route expands to at least its root's cell, so emptiness
              # is the raw list's, and reading it forces no route (a subtree route's gather included).
              hasBucket =
                let
                  b = (rawTable.${c} or { }).${n} or [ ];
                in
                if isList b then b != [ ] else rawBucketOf c n != [ ];
              base =
                if own ? ${c} then
                  {
                    classes = own.${c};
                    elementIds = (nc.elementIds or { }).${c} or null;
                    occurrenceIds = occIdsOf n c;
                  }
                else
                  {
                    classes = [ ];
                    elementIds = [ ];
                    occurrenceIds = [ ];
                  };
              stripped = if terminals ? ${c} || !(own ? ${c}) then null else strippedOwn c n nc;
              b = if stripped == null then base else stripped;
              appendWrapper = if terminals ? ${c} then hasBucket else hasBucket && leftover c n != [ ];
            in
            if appendWrapper then
              {
                classes = b.classes ++ [ (wrapper c n) ];
                elementIds = if b.elementIds == null then null else b.elementIds ++ [ null ];
                occurrenceIds = if b.occurrenceIds == null then null else b.occurrenceIds ++ [ null ];
              }
            else
              b;
          cells = listToAttrs (
            map (c: {
              name = c;
              value = cellOf c;
            }) classNames
          );
          field =
            f:
            listToAttrs (
              concatMap (
                c:
                if cells.${c}.${f} == null then
                  [ ]
                else
                  [
                    {
                      name = c;
                      value = cells.${c}.${f};
                    }
                  ]
              ) classNames
            );
        in
        if targetClasses == [ ] && !(any (c: !(terminals ? ${c})) (attrNames own)) then
          {
            entry = nc;
            occ = (projected.occurrenceIds or { }).${n} or null;
          }
        else
          {
            # `byClass` is the projection's view of the classes this rewrites, so it goes with them. An
            # entry without one is not copied to drop it: a relay hop allocates nothing for the view.
            # One with one is copied once, and its rewritten fields land in one update.
            entry =
              if nc ? byClass then
                removeAttrs nc projectionViews
                // (
                  if nc ? elementIds then
                    {
                      classes = mapAttrs (c: _: cells.${c}.classes) cells;
                      elementIds = field "elementIds";
                    }
                  else
                    { classes = mapAttrs (c: _: cells.${c}.classes) cells; }
                )
              else
                nc
                // {
                  classes = mapAttrs (c: _: cells.${c}.classes) cells;
                }
                // (if nc ? elementIds then { elementIds = field "elementIds"; } else { });
            occ = field "occurrenceIds";
          }
      ) nodes;
      nodes' = mapAttrs (n: _: perNode.${n}.entry) nodes;
      occurrenceIds' = mapAttrs (n: _: perNode.${n}.occ) (projected.occurrenceIds or { });

      # ── DIAGNOSTICS (data) AND THE CHECK (a separate value) ──
      # `cycles` and `affected` walk the WELL-FORMED graph, so a malformed route hides no cycle and no
      # field throws; a malformed route reaches `check` through its target's `refusing` entry.
      unresolvedChecked =
        let
          byR = groupBy (
            u:
            toJSON [
              (u.producer or null)
              (u.name or null)
            ]
          ) unresolved;
          dups = filter (k: length byR.${k} > 1) (attrNames byR);
        in
        if dups != [ ] then
          let
            d = byR.${head dups};
          in
          throw "${pre}: unresolved: duplicate route ${rName (head d)} (${toString (length d)} declarations: ${sitesOf d})"
        else
          map (
            u:
            if
              !(isAttrs u)
              || !(isString (u.name or null))
              || !(isString (u.producer or null))
              || !(builtins.elem (u.status or null) [
                "N"
                "E"
                "R"
              ])
            then
              throw "${pre}: unresolved: each entry is { name; producer; site; required; status = \"N\" | \"E\" | \"R\"; reason; }"
            else if builtins.removeAttrs u unresolvedKeys != { } then
              refuseUndeclared "${pre}: unresolved: ${rName u}" unresolvedKeys u
            else
              u // { required = u.required or true; }
          ) unresolved;
      targets = concatMap (
        c:
        map (n: { inherit c n; }) (
          filter (
            n:
            if allChecked then
              itemsOf c n != [ ]
            else
              let
                t = tryEval (itemsOf c n != [ ]);
              in
              !t.success || t.value
          ) (attrNames routes.${c})
        )
      ) (attrNames routes);
      refusing = filter (
        t:
        !(tryEval (
          builtins.deepSeq (map
            (d: [
              d.occ.key
              d.chunks
            ])
            (
              if hasCycle t.c t.n then
                throw "cycle"
              else if sharedOk t.c t.n then
                [ ]
              else
                receivedFilled t.c t.n
            )
          ) true
        )).success
      ) targets;
      # Every state any bucket reaches, and the cyclic ones (gen-graph `cycles` over the closed set).
      globalRoot = toJSON [ "all" ];
      succAll =
        key:
        if key == globalRoot then
          concatMap (c: concatMap (if allChecked then itemsOf c else okItemsOf c) (attrNames routes.${c})) (
            attrNames routes
          )
        else
          wellFormed.succK key;
      allCyclic = filter (k: k != globalRoot) (
        graph.cycles {
          nodes = [ globalRoot ] ++ graph.reachableVia succAll globalRoot;
          edges = key: keysOf (succAll key);
        }
      );
      diagnostics = {
        cycles = uniqueOrdered (
          map (
            k:
            let
              x = wellFormed.stateOf k;
            in
            "${rName x.r} into ${at x.c x.n}"
          ) allCyclic
        );
        affected = map (t: at t.c t.n) (filter (t: wellFormed.hasCycle t.c t.n) targets);
        refusing = map (t: at t.c t.n) refusing;
        unresolved = unresolvedChecked;
        unrouted = map rName (filter (u: !u.required && u.status != "R") unresolvedChecked);
        excluded = map (u: {
          route = rName u;
          inherit (u) required;
          reason = u.reason or null;
        }) (filter (u: u.status == "E") unresolvedChecked);
        # ADR-0026's boundary diagnostic: each subtree route's withheld edges, the containment entity,
        # the letter and the blocking marks' names. Data, never a refusal.
        withheld = concatMap (
          g:
          map (w: {
            route = rName g.r;
            inherit (w) node label marks;
          }) g.withheld
        ) subtreeRoutes;
      };
      failing =
        map (
          u:
          "${rName u} (${
            if u.status == "R" then
              "refused"
            else if u.status == "E" then
              "required, excluded"
            else
              "required, no target"
          }: ${toString (u.reason or "no reason given")})"
        ) (filter (u: u.status == "R" || u.required) unresolvedChecked)
        ++ map (r: "${r} (on a forwarding cycle)") diagnostics.cycles
        ++ map (t: "target ${t} refuses its forwarded content (read the target for the reason)") (
          filter (t: !(builtins.elem t diagnostics.affected)) diagnostics.refusing
        );
      check =
        if failing == [ ] then
          true
        else
          throw "${pre}: check: ${toString (length failing)} route(s) fail: ${concatStringsSep "; " failing}";
    in
    builtins.seq _routesCheck {
      projected =
        projected
        // {
          nodes = nodes';
        }
        // (if projected ? occurrenceIds then { occurrenceIds = occurrenceIds'; } else { });
      inherit diagnostics check;
      # THE DERIVED CLASSIFICATION, materialised (ADR-0012 clause 2): the well-formed subtree routes
      # that are OPEN (walk `across`), by route identity; every other subtree route is enclosed.
      openRoutes = map (g: rName g.r) (filter (g: g.open) subtreeRoutes);
    };
in
{
  forward =
    prelude.door
      {
        name = "gen-delivery.forward";
        optional = [
          "routes"
          "unresolved"
        ];
      }
      (
        o: terminals: projected:
        forwardCore o terminals projected
      );
}
