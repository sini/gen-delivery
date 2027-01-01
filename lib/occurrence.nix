# WHAT ONE OCCURRENCE LEADS TO (`membershipGraph.<node>.occurrenceAt`). An item is content, delivered once for all who
# include it, and its successors are those of any of them. An occurrence is an item and for whom it was included: a key
# names both, and what it leads to is read off the relation's row (gen-aspects `byNode.<node>.occurrences`), which says for
# each occurrence what it leads to, and what it follows at each place. No entry of an item is read.
#
# A COPY THAT STANDS FOR SEVERAL. Equal copies of a named value are one item, which leads to what any of them leads to.
# For one who wrote another copy than the delivered one, the key names that copy by where it is written (`at`), and its
# cuts and its functions are read there. An include is led to where that copy lists it: at the same position or, where a
# package of the same path has another one there, at any of its own.
#
# A key is a root, or a successor of such a key. Its text is `occurrence:` and `[ item of at ]`: `of` is a key of the
# relation's row, `at` is `null` or `[ anchor position ]`.
{
  prelude,
  # the node's row, and the item under a key, or null
  nodeName,
  row,
  itemOf,
  # the published item under a key, and the items that are made once
  itemAt,
  items,
  roots,
  # the key that an item is delivered under, and its steps as the order takes them
  keyIn,
  itemSites,
  contentItem,
  placeIn,
  reach,
  instanceItem,
  nodeItem,
}:
let
  occurrences =
    row.occurrences
      or (throw "gen-delivery: membershipGraph: node '${nodeName}': the instance relation says nothing of its occurrences (`byNode.${nodeName}.occurrences`), which `occurrenceAt` reads. Make it with gen-aspects' `instancesFor`.");
  prefix = "occurrence:";
  keyFor =
    item: of: at:
    prefix
    + builtins.toJSON [
      item
      of
      at
    ];
  read =
    key:
    let
      named = builtins.match "${prefix}(.*)" key;
    in
    if named == null then null else builtins.fromJSON (builtins.head named);
  isRoot = builtins.groupBy (k: k) roots;
  anchorOf = i: i.anchor or i.id;
  instOf = anchor: if row.instantiates ? ${anchor} then anchor else null;
  isInstance = i: i.inst != null && i.pos == [ ];
  drop = n: xs: builtins.genList (j: builtins.elemAt xs (n + j)) (builtins.length xs - n);
  # Each site with its position.
  sitesAt = i: prelude.imap0 (j: site: { inherit j site; }) (itemSites i);
  below = i: x: contentItem i x.j x.site;
  # What is written at a place, or null where nothing is.
  writtenAt =
    at:
    builtins.foldl'
      (
        i: j:
        let
          sites = itemSites i;
          site = builtins.elemAt sites j;
        in
        if i == null || j >= builtins.length sites || site.kind != "content" then
          null
        else
          contentItem i j site
      )
      (
        let
          anchor = builtins.elemAt at 0;
        in
        if instOf anchor != null then instanceItem anchor else nodeItem anchor
      )
      (builtins.elemAt at 1);
  placeAt = at: placeIn (builtins.elemAt at 0) (builtins.elemAt at 1);
  # Everything written in a copy: its own sites and those of the inline content in it. A named value in it is a copy
  # itself and says its own.
  within =
    i:
    builtins.concatMap (
      x:
      [
        (
          x
          // {
            place = placeIn (anchorOf i) i.pos;
            of = i;
          }
        )
      ]
      ++ (
        let
          c = below i x;
        in
        if x.site.kind == "content" && !(c ? k2) then within c else [ ]
      )
    ) (sitesAt i);
  # An item's successors, each with its place among them: the instances by aspect and id. One table for all who ask, so
  # that the question for one of them does not pass over what the item leads to for the others.
  stepsOf =
    item:
    let
      steps = builtins.partition (x: x.to != null && isInstance x.to) (
        prelude.imap0 (n: k: {
          inherit n k;
          to = itemOf k;
        }) (itemAt item).successors
      );
    in
    {
      others = steps.wrong;
      instances = builtins.mapAttrs (_: builtins.groupBy (x: x.to.inst)) (
        builtins.groupBy (x: builtins.head row.instantiates.${x.to.inst}) steps.right
      );
    };
  shared = builtins.mapAttrs (item: _: stepsOf item) items;
in
key:
let
  given = read key;
  item = if given == null then key else builtins.elemAt given 0;
  i = itemOf item;
  of =
    if given != null then
      builtins.elemAt given 1
    else if i != null && i.inst != null then
      i.inst
    else
      "";
  at = if given == null then null else builtins.elemAt given 2;
  found = itemAt item;
  known = occurrences.${of};

  # ── where this occurrence's content is written ──
  # of the delivered item: how deep it stands in the copy that it is, or is written in
  depth =
    if i ? k2 then
      0
    else
      builtins.length i.pos
      - builtins.length (builtins.elemAt (builtins.fromJSON (prelude.last i.within)) 1);
  sub = drop (builtins.length i.pos - depth) i.pos;
  here =
    if at == null then
      [
        (anchorOf i)
        i.pos
      ]
    else
      [
        (builtins.elemAt at 0)
        (builtins.elemAt at 1 ++ sub)
      ];
  place = placeAt here;
  copy = within (writtenAt at);
  listed = builtins.mapAttrs (_: map (x: x.place)) (
    builtins.groupBy (x: x.site.target) (builtins.filter (x: x.site.kind == "local") copy)
  );
  follows =
    target:
    let
      places = listed.${target} or [ ];
      there = p: known.follows == null || builtins.elem target (known.follows.${p} or [ ]);
    in
    if at == null || builtins.elem place places then there place else builtins.any there places;

  # ── the named values written here, each by its key and the places of this occurrence's copies ──
  writtenHere =
    let
      self = if at == null then i else writtenAt here;
      atSelf = if self == null then [ ] else builtins.filter (x: x.site.kind == "content") (sitesAt self);
      # a package that holds the same value elsewhere
      elsewhere = builtins.groupBy (c: c.k2) (
        builtins.filter (c: c ? k2) (
          map (x: below x.of x) (builtins.filter (x: x.site.kind == "content") copy)
        )
      );
      same = builtins.groupBy (c: c.k2) (builtins.filter (c: c ? k2) (map (below self) atSelf));
    in
    builtins.groupBy (x: x.key) (
      builtins.concatMap (
        x:
        let
          c = below i x;
        in
        if x.site.kind != "content" || !(c ? k2) then
          [ ]
        else
          map (w: {
            key = keyIn c;
            at = [
              (anchorOf w)
              w.pos
            ];
          }) (if at == null then [ c ] else same.${c.k2} or elsewhere.${c.k2} or [ ])
      ) (sitesAt i)
    );

  firstAt = builtins.listToAttrs (
    prelude.imap0 (n: name: {
      inherit name;
      value = n;
    }) found.successors
  );
  steps = shared.${item} or (stepsOf item);
  # the instances that it leads to
  applied =
    builtins.concatMap
      (
        aspect:
        builtins.concatMap (
          o:
          map (x: {
            inherit (x) n;
            keys = [ (keyFor x.k o null) ];
          }) (steps.instances.${aspect}.${occurrences.${o}.instance or o} or [ ])
        ) known.leads.${aspect}
      )
      (
        builtins.filter (a: a != holder && follows a) (
          builtins.attrNames (builtins.intersectAttrs steps.instances known.leads)
        )
      );
  next =
    {
      n,
      k,
      to,
    }:
    if to == null then
      [ k ]
    else if to.pos == [ ] then
      (if follows to.id then [ (keyFor k of null) ] else [ ])
    else if to ? k2 then
      # said at its first place among the successors, for all of this occurrence's copies
      if firstAt.${k} != n then
        [ ]
      else
        map (
          w:
          keyFor k of (
            if
              w.at == [
                (anchorOf to)
                to.pos
              ]
            then
              null
            else
              w.at
          )
        ) (writtenHere.${k} or [ ])
    else
      [ (keyFor k of at) ];

  # The relation keeps the functions written in a body on one edge, by the name of the aspect they are written in. An
  # item leads to those written in it, and to that aspect where it names it itself.
  holder = if i == null || i.inst == null then null else builtins.head row.instantiates.${i.inst};
  inst = instOf (builtins.elemAt here 0);
  own =
    if holder == null || inst == null || row.instantiates.${inst} != [ holder ] then
      [ ]
    else
      let
        all = i.parts.${holder} or (reach inst holder);
        inBody = builtins.concatStringsSep "" (map (j: "includes/${toString j}/") (builtins.elemAt here 1));
        sites = sitesAt i;
        named =
          follows holder
          && builtins.any (
            x: x.site.kind == "local" && x.site.target == holder && !(x.site.part or false)
          ) sites;
        keys =
          builtins.concatMap (x: known.parts."${inBody}includes/${toString x.j}" or [ ]) sites
          ++ (if named then known.leads.${holder} or [ ] else [ ]);
      in
      builtins.concatMap (
        o:
        map (x: keyFor (keyIn x) o null) (
          builtins.filter (x: x.inst == (occurrences.${o}.instance or o)) all
        )
      ) keys;
in
# `null`: the node has no such occurrence, or a plain item's key that is no root was given.
if
  found == null || !(occurrences ? ${of}) || given == null && i.inst == null && !(isRoot ? ${key})
then
  null
else
  {
    inherit item;
    # An occurrence that lost its list leads to nothing that stands in it.
    successors =
      if known.follows == { } then
        [ ]
      else
        builtins.concatMap (x: x.keys) (
          builtins.sort (a: b: a.n < b.n) (
            map (x: {
              inherit (x) n;
              keys = next x;
            }) steps.others
            ++ applied
          )
        )
        ++ own;
  }
