{
  aspects,
  genMerge,
  scope,
  graph,
  identity,
  algebra,
  prelude,
  libSrc,
  label,
  n,
}:
let
  cnf.keySemantics.c.category = "class";
  values =
    (genMerge.evalModuleTree { } [
      ((aspects.mkAspectSchema cnf).mkAspectModule { })
      {
        aspects = {
          shared.description = "holder";
          seed.description = "independent";
          marker.c.mark = "admitted";
        };
      }
    ]).config;
  facts = aspects.projectionFacts cnf values.aspects;
  relation = {
    vertices = { };
    instantiates = { };
    reaches = { };
    nestedAt = { };
    declined = {
      reaches = { };
      nestedAt = { };
    };
    containment = { };
    innermost = { };
  };
  rows = {
    iceberg.members = [ "shared" ];
    igloo.members = [
      "shared"
      "seed"
    ];
    tux.members = [ ];
  };
  tag = "conditional";
  site = {
    kind = "element";
    inherit tag;
    pos = [ 0 ];
    request = {
      entity = "igloo";
      view = "contained";
      aspect = "seed";
      negative = false;
    };
    guard = aspects.guard (aspects.pred.eq [ "answer" ] true) { includes = [ "marker" ]; };
    bodySites = [
      {
        kind = "local";
        target = "marker";
      }
    ];
  };
  # Supply placement evidence at the same boundary as tests/membership.nix.
  delivery = import libSrc {
    inherit
      graph
      identity
      algebra
      prelude
      ;
    scope = scope // {
      wellFormed = q: builtins.trace label (scope.wellFormed q);
    };
    aspects = aspects // {
      mkGuardVocab =
        cnf:
        let
          vocab = aspects.mkGuardVocab cnf;
        in
        vocab
        // {
          fires = throw "membership bypassed the staged guard";
          prepareFiring = g: builtins.trace (label + "-prepare") (ctx: vocab.fires ctx g);
        };
      instancesFor = _: _: _: _: {
        facts = facts // {
          includeSitesOf = facts.includeSitesOf // {
            shared = [ site ];
          };
        };
        placed = builtins.mapAttrs (_: _: { }) rows;
        placedById = builtins.mapAttrs (_: _: { }) rows;
        views = builtins.mapAttrs (_: _: relation) rows;
      };
    };
  };
  p = delivery.project {
    order = "preorder";
    selectNodes = _: builtins.mapAttrs (_: row: { aspects = row.members; }) rows;
    membership = {
      inherit rows tag;
      suppliers = { };
      containment = builtins.mapAttrs (name: _: {
        identity = name;
        parent = null;
      }) rows;
    };
  } cnf values;
  read = name: builtins.length p.nodes.${name}.classes.c;
  positive = read "igloo";
  local = read "iceberg";
  whole = map read (builtins.attrNames rows);
in
{
  whole = whole ++ whole;
  positive = [
    positive
    positive
  ];
  two = [
    local
    positive
    local
  ];
  lazy = p.membership.ask "igloo" "marker";
}
.${n}
