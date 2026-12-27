# The shared input to admission and projection. Placement owns the application thunks.
{
  aspects,
  graph,
  scope,
  prelude,
  projectCore,
}:
opts: cnf: values:
let
  inherit (builtins)
    attrNames
    attrValues
    mapAttrs
    concatMap
    listToAttrs
    filter
    elem
    toJSON
    ;
  input = opts.membership;
  inherit (input)
    rows
    suppliers
    containment
    tag
    ;
  tree = values.aspects or { };
  nodes =
    if !(opts ? selectNodes) then
      throw "gen-delivery: project: membership requires selectNodes"
    else
      opts.selectNodes values;
  rowNames = attrNames rows;
  # Edges between receivers describe dependencies only. Only containment and explicit routes carry support.
  set =
    xs:
    listToAttrs (
      map (name: {
        inherit name;
        value = true;
      }) xs
    );
  source = listToAttrs (
    map (name: {
      name = containment.${name}.identity;
      value = name;
    }) rowNames
  );
  children = builtins.groupBy (n: containment.${n}.parent) (
    filter (n: containment.${n}.parent != null && !(containment.${n}.marked or false)) rowNames
  );
  placed = aspects.instancesFor cnf tree {
    inherit suppliers containment;
    placement = mapAttrs (n: _: [ n ]) rows;
  } rows;
  inherit (placed) facts views;
  canonical =
    k: facts.nodeIdOf.${k} or (throw "gen-delivery: project: unknown membership root '${k}'");
  # Without incoming support, local and contained membership denote the same atom.
  own =
    n: a:
    if perRow.${n}.separate then
      toJSON [
        "own"
        n
        a
      ]
    else
      member n a;
  member =
    n: a:
    toJSON [
      "contained"
      n
      a
    ];
  prepareFiring = (aspects.mkGuardVocab (cnf // { nodeKinds = [ "answer" ]; })).prepareFiring;
  routeSets = attrValues (input.routes or { });
  incoming = n: concatMap (routes: routes.${n} or [ ]) routeSets;
  cuts = map (
    cut:
    if
      builtins.isAttrs cut
      && builtins.isString (cut.receiver or null)
      && builtins.isString (cut.target or null)
      && (
        if cut ? child then
          builtins.isString cut.child
          &&
            attrNames cut == [
              "child"
              "receiver"
              "target"
            ]
        else
          builtins.isString (cut.source or null)
          && builtins.isList (cut.pos or null)
          && builtins.all (i: builtins.isInt i && i >= 0) cut.pos
          && cut.pos != [ ]
          &&
            attrNames cut == [
              "pos"
              "receiver"
              "source"
              "target"
            ]
      )
    then
      cut
    else
      throw "gen-delivery: project: membership cut requires a receiver, target and child or source position"
  ) (input.cuts or [ ]);
  blocked =
    receiver: source: pos: target:
    elem {
      inherit
        receiver
        source
        pos
        target
        ;
    } cuts;
  perRow = mapAttrs (
    n: row:
    let
      request =
        anchor: s:
        let
          where = "gen-delivery: project: receiver '${n}', source '${anchor}', include ${toJSON s.pos}";
          q = s.request;
          target = source.${q.entity} or (throw "${where}: unknown entity '${q.entity}'");
          aspect =
            if facts.nodeData ? ${q.aspect} then q.aspect else throw "${where}: unknown aspect '${q.aspect}'";
          outputs = filter (k: !(blocked n anchor s.pos k)) (
            map (
              x:
              if x.kind == "local" && !(aspects.isGuardLeaf facts.nodeData.${x.target}) then
                x.target
              else
                throw "${where}: conditional requires a static reference body"
            ) s.bodySites
          );
          # Reuse the two checked outcomes when the model selects a polarity.
          decide = prepareFiring s.guard;
          on = decide { answer = true; };
          off = decide { answer = false; };
          verdict = result target (member target aspect);
          admitted =
            if verdict == "undefined" then
              throw "${where}: unresolved membership '${target}/${aspect}'"
            else if verdict == "true" then
              on
            else
              off;
        in
        if on != (!q.negative) || off != q.negative then
          throw "${where}: condition does not match declared polarity"
        else if s.tag != tag then
          throw "${where}: unsupported include element '${s.tag}'"
        else
          {
            inherit
              target
              aspect
              outputs
              verdict
              admitted
              ;
            inherit (q) negative;
            inherit (s) pos;
          };
      inspect =
        anchor: path: sites:
        let
          collect =
            i: s:
            if s.kind == "element" && s.tag == tag then
              let
                gate = request anchor s;
              in
              {
                gates = [ gate ];
                refs = [ ];
                site = s // {
                  admittedTargets = if gate.admitted then gate.outputs else [ ];
                };
              }
            else if s.kind == "element" && opts ? handledElements.${s.tag} then
              {
                refs = [ ];
                gates = [ ];
                site = s;
              }
            else if s.kind == "local" then
              if blocked n anchor (path ++ [ i ]) s.target then
                {
                  refs = [ ];
                  gates = [ ];
                  site = {
                    kind = "element";
                    inherit tag;
                    admittedTargets = [ ];
                  };
                }
              else
                {
                  refs = [ s.target ];
                  gates = [ ];
                  site = s;
                }
            else if s.kind == "content" then
              let
                r = inspect anchor (path ++ [ i ]) s.sites;
              in
              r
              // {
                site = s // {
                  sites = r.sites;
                };
              }
            else
              throw "gen-delivery: project: receiver '${n}', source '${anchor}': unresolved ${s.kind} include";
          parts = prelude.imap0 collect sites;
        in
        {
          refs = concatMap (p: p.refs) parts;
          gates = concatMap (p: p.gates) parts;
          sites = map (p: p.site) parts;
        };
      static = mapAttrs (a: inspect a [ ]) facts.includeSitesOf;
      byId = mapAttrs (id: v: inspect id [ ] v.sites) placed.placedById.${n};
      applied = mapAttrs (_: vs: map (v: byId.${v.id}) vs) placed.placed.${n};
      records = mapAttrs (
        a: entry:
        let
          rs = if aspects.isGuardLeaf entry then applied.${a} or [ ] else [ static.${a} ];
        in
        {
          refs = concatMap (r: r.refs) rs;
          gates = concatMap (r: r.gates) rs;
        }
      ) facts.nodeData;
      # A declared guard without an application is supported only after admission.
      active = a: !(aspects.isGuardLeaf facts.nodeData.${a}) || applied.${a} or [ ] != [ ];
      declined = views.${n}.declined;
      closed =
        a:
        elem a (declined.reaches.${n} or [ ])
        || builtins.any (xs: elem a xs) (attrValues (declined.nestedAt.${n} or { }));
      roots = map canonical row.members;
      explicit = filter active roots;
      # Direct, active roots and their unconditional children need no prerequisite.
      unconditional = set (explicit ++ concatMap (k: filter active records.${k}.refs) explicit);
      closure = graph.reachableFrom {
        edges =
          a: if a == "" then roots else records.${a}.refs ++ concatMap (g: g.outputs) records.${a}.gates;
      } "";
      pending = map (a: {
        atom = own n a;
        verdict = "undefined";
      }) (filter (a: !(active a) && !(closed a)) closure);
      gates = concatMap (a: records.${a}.gates) closure;
      links =
        map (child: {
          target = child;
          kind = "child";
        }) (children.${n} or [ ])
        ++ map (r: {
          target =
            if rows ? ${r.from.node} && r.from.select.occurrence.node or null == r.from.node then
              r.from.node
            else
              throw "gen-delivery: project: membership requires an occurrence route at '${n}'";
          kind = "route";
          id = r.from.select.occurrence.id;
        }) (incoming n);
      dependencies = attrNames (set (map (g: g.target) (gates ++ links)));
      rules =
        map (a: { head = own n a; }) explicit
        ++ concatMap (
          a:
          let
            before = own n a;
            required = if unconditional ? ${a} then [ ] else [ before ];
          in
          prelude.optional perRow.${n}.separate {
            head = member n a;
            pos = [ before ];
          }
          ++ map (k: {
            head = own n k;
            pos = required;
          }) (filter active records.${a}.refs)
          ++ concatMap (
            g:
            map (
              k:
              let
                dep = member g.target g.aspect;
              in
              {
                head = own n k;
                pos = required ++ prelude.optional (!g.negative) dep;
                neg = prelude.optional g.negative dep;
              }
            ) g.outputs
          ) records.${a}.gates
        ) closure
        ++ concatMap (
          l:
          if l.kind == "child" then
            map
              (a: {
                head = member n a;
                pos = [ (member l.target a) ];
              })
              (
                filter (
                  target:
                  !(elem {
                    receiver = n;
                    child = l.target;
                    inherit target;
                  } cuts)
                ) (attrNames facts.nodeData)
              )
          else
            [
              {
                head = member n l.id;
                pos = [ (own l.target l.id) ];
              }
            ]
        ) links;
    in
    {
      inherit
        gates
        rules
        dependencies
        pending
        ;
      separate = links != [ ] || (input.external or [ ]) != [ ];
      reach =
        if builtins.all (k: k == n) dependencies then
          { ${n} = true; }
        else
          set ([ n ] ++ graph.reachableFrom { edges = k: perRow.${k}.dependencies; } n);
      component = filter (k: perRow.${k}.reach ? ${n}) (attrNames perRow.${n}.reach);
      model = solve perRow.${n}.component;
      # Keep one slot per original site, including empty and multiple-target replacements.
      projection = facts // {
        includeSitesOf = mapAttrs (_: r: r.sites) static;
        appliedSites =
          i: byId.${i}.sites or (throw "gen-delivery: missing placed occurrence '${i}' on '${n}'");
      };
    }
  ) rows;
  # Memoize each component under the least mutually reachable receiver.
  result = n: perRow.${builtins.head perRow.${n}.component}.model.verdict;
  solve =
    members:
    let
      clauses = concatMap (n: perRow.${n}.rules) members;
      body = attrNames (set (concatMap (r: (r.pos or [ ]) ++ (r.neg or [ ])) clauses));
      # Only edges leaving this component import a verdict. Recursion inside it stays in Scope.
      imports =
        if builtins.all (n: builtins.all (k: elem k members) perRow.${n}.dependencies) members then
          [ ]
        else
          concatMap (
            atom:
            let
              target = builtins.elemAt (builtins.fromJSON atom) 1;
            in
            prelude.optional (!(elem target members)) {
              inherit atom;
              verdict = result target atom;
            }
          ) body;
      carried = filter (e: elem (builtins.elemAt (builtins.fromJSON e.atom) 1) members) (
        input.external or [ ]
      );
      solved = scope.wellFoundedModel (carried ++ imports ++ concatMap (n: perRow.${n}.pending) members) (
        scope.mkProgram clauses
      );
    in
    if solved.converged then
      solved
    else
      throw "gen-delivery: membership did not converge for '${builtins.head members}'";
  verdict =
    n: a:
    if !(builtins.isString n && rows ? ${n}) then
      throw "gen-delivery: unknown membership receiver '${
        if builtins.isString n then n else builtins.typeOf n
      }'"
    else if !(builtins.isString a && facts.nodeData ? ${a}) then
      throw "gen-delivery: unknown membership aspect '${
        if builtins.isString a then a else builtins.typeOf a
      }' on '${n}'"
    else
      result n (member n a);
  ask =
    n: a:
    let
      v = verdict n a;
    in
    if v == "undefined" then throw "gen-delivery: unresolved membership '${n}/${a}'" else v == "true";
  # A local view consumes the prepared site records, never the original unlowered includes.
  projections = mapAttrs (
    n: node:
    if !(rows ? ${n}) || (node.aspects or [ ]) != rows.${n}.members then
      throw "gen-delivery: project: membership roots disagree on '${n}'"
    else
      projectCore (
        (removeAttrs opts [ "membership" ])
        // {
          selectNodes = _: { ${n} = node; };
          deliveryClasses = builtins.intersectAttrs { ${n} = null; } (opts.deliveryClasses or { });
          instances = views.${n};
          preparedFacts = perRow.${n}.projection;
        }
      ) cnf values
  ) nodes;
in
if
  !(builtins.isAttrs input && input ? rows && input ? suppliers && input ? containment && input ? tag)
then
  throw "gen-delivery: project: membership requires rows, suppliers, containment and tag"
else if !(builtins.isString tag && tag != "" && !builtins.hasContext tag) then
  throw "gen-delivery: project: membership tag must be a nonempty string"
else if !(builtins.isAttrs rows && builtins.isAttrs suppliers && builtins.isAttrs containment) then
  throw "gen-delivery: project: membership rows, suppliers and containment must be attribute sets"
else if !(placed ? views && placed ? placedById) then
  throw "gen-delivery: project: membership requires placed occurrence evidence from gen-aspects"
else if opts ? instances then
  throw "gen-delivery: membership owns instances"
else
  {
    aspects = facts.registry;
    inherit containment;
    innermost = mapAttrs (n: _: views.${n}.innermost.${n}) nodes;
    nodes = mapAttrs (n: p: p.nodes.${n}) projections;
    occurrenceIds = mapAttrs (n: p: p.occurrenceIds.${n}) projections;
    occurrenceGraph = mapAttrs (n: p: p.occurrenceGraph.${n}) projections;
    membership = {
      inherit ask verdict views;
      decisions = mapAttrs (_: r: r.gates) perRow;
    };
  }
