# A TREE WITH CUTS, READ EVERY WAY A NODE'S CONTENT IS READ. Outside ./tests, since every file there is a
# test module.
#
# Host `h` holds the users `ann` and `bob`. An aspect `x` carries the class value `T.marks = [ "x" ]`, so
# what a node has is a sorted list of names, and it is read four ways: `membershipGraph`, `project`,
# `realize` with a module evaluation for its terminal, and, for a yes, a no or a "not decided",
# `undecided` beside the graph. `both` builds a program twice, with every list the program hands to its
# argument as written and reversed: an answer never depends on the order.
{
  aspects,
  doorOver,
  genDelivery,
  genMerge,
}:
let
  inherit (builtins)
    attrNames
    concatMap
    elem
    filter
    ;
  src = n: "entity:${builtins.hashString "sha256" n}";
  entity = parent: key: n: {
    inherit parent key;
    identity = src n;
    marked = false;
    bindings = { };
  };
  entry = name: value: { inherit name value; };
  sort = builtins.sort builtins.lessThan;
  words = v: if builtins.isList v then builtins.concatStringsSep " " v else v;
  marksOf =
    t:
    if t == null then
      [ ]
    else
      (genMerge.evalModuleTree { } [
        {
          options.marks = genMerge.mkOption {
            type = genMerge.types.listOf genMerge.types.str;
            default = [ ];
          };
        }
        t
      ]).config.marks;
in
rec {
  inherit
    marksOf
    sort
    src
    words
    ;
  m = n: { T.marks = [ n ]; };
  inc = includes: { inherit includes; };
  cut = without: { inherit without; };
  cnf = {
    nodeKinds = null;
    keySemantics = {
      T.category = "class";
      without.category = "cut";
    };
  };
  # `scopes.<name>`: its members, or `{ members; user ? ; host ? ; }`, a scope that binds ann too, or another
  # scope of the host named. `fns`: the aspects that are functions of coordinates; `placed`: the functions that
  # stand in a list, which are no aspects; `values`: what a host, or every user, is supplied as.
  run =
    {
      defs,
      scopes,
      fns ? { },
      placed ? { },
      values ? { },
      cuts ? { },
      nodeKinds ? null,
      # whether the cut key is declared at all
      keyed ? true,
      # whether an undeclared key is refused
      closed ? false,
      # the class keys beside `T`
      classes ? [ ],
      # what is mounted into every aspect
      modules ? [ ],
      wrap ? (ref: ref),
    }:
    let
      supplied = values;
    in
    rec {
      door = doorOver (fns // placed);
      config = cnf // {
        inherit nodeKinds;
        ${if closed then "closedKeys" else null} = true;
        ${if modules == [ ] then null else "aspectModules"} = modules;
        keySemantics =
          (if keyed then cnf.keySemantics else removeAttrs cnf.keySemantics [ "without" ])
          // builtins.listToAttrs (map (k: entry k { category = "class"; }) classes);
        ref = wrap door.ref;
      };
      values =
        (genMerge.evalModuleTree { } (
          [ ((aspects.mkAspectSchema config).mkAspectModule { }) ]
          ++ map (d: { aspects = d; }) (defs ++ [ (removeAttrs door.nodes (attrNames placed)) ])
        )).config;
      hosts = filter (h: !(scopes.${h} ? host)) (attrNames scopes);
      membersOf = h: scopes.${h}.members or scopes.${h};
      instances =
        aspects.instancesFor config values.aspects
          {
            suppliers = builtins.listToAttrs (map (h: entry (src h) { host = supplied.host or h; }) hosts) // {
              ${src "ann"}.user = supplied.user or "ann";
              ${src "bob"}.user = supplied.user or "bob";
            };
            containment = builtins.listToAttrs (map (h: entry h (entity null "host" h)) hosts) // {
              ann = entity "h" "user" "ann";
              bob = entity "h" "user" "bob";
            };
            inherit cuts;
          }
          (
            builtins.mapAttrs (h: s: {
              members = membersOf h;
              sources = {
                host = src (s.host or h);
              }
              // (if s ? user then { user = src "ann"; } else { });
            }) scopes
          );
      projectWith =
        options:
        genDelivery.project (
          { selectNodes = _: builtins.mapAttrs (h: _: { aspects = membersOf h; }) scopes; } // options
        ) config values;
      projected = projectWith { inherit instances; };
      realized = genDelivery.realize { } { T = { modules, ... }: concatMap marksOf modules; } projected;
      ids = (aspects.graphFacts config values.aspects).nodeIdOf;
    };
  try =
    x:
    let
      r = builtins.tryEval (builtins.deepSeq x x);
    in
    if r.success then r.value else "REFUSED";
  members =
    r: h:
    let
      inherit (r.projected.membershipGraph.${h}) items;
    in
    sort (concatMap (k: marksOf (items.${k}.entry.T or null)) (attrNames items));
  # What a reader may say of aspect `a` at `h` (gen-delivery README, `undecided`).
  answer =
    r: h: a:
    let
      inherit (r.projected.membershipGraph.${h}) undecided;
      blind = rows: builtins.any (k: rows.${k}.opaque) (attrNames rows);
    in
    if elem a (members r h) then
      "yes"
    else if blind undecided.items || blind undecided.behind || undecided.behind ? ${r.ids.${a}} then
      "undecided"
    else
      "no";
  # What a node has, one text where every way agrees.
  has =
    r: h:
    let
      asked = words (try (members r h));
      projected = words (try (sort (concatMap marksOf r.projected.nodes.${h}.classes.T)));
      realized = words (try (sort (r.realized.T.${h} or [ ])));
    in
    if asked == projected && projected == realized then
      asked
    else
      { inherit asked projected realized; };
  rev =
    xs: builtins.genList (i: builtins.elemAt xs (builtins.length xs - 1 - i)) (builtins.length xs);
  # `f` takes the order and gives a program; `read` reads what it built.
  inBoth =
    read: f:
    let
      written = read (run (f (xs: xs)));
      reversed = read (run (f rev));
    in
    if written == reversed then written else { inherit written reversed; };
  both = f: inBoth (r: has r "h") f;
  ask = a: inBoth (r: words (try (answer r "h" a)));
}
