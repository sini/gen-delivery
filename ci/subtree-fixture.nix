# The subtree-route fixture (den-hoag-esbvg, arm C2), shared by `tests/subtree-routes.nix` and
# `tests-error-forward.nix`. Invented names only (ADR-0035), over the REAL `aspects.instancesFor`,
# `project`, `forward` and `realize`.
#
# Containment: bolt ⊃ thread ⊃ fibre; bobbin; selvage (marked, the isolation mark) ⊃ tuft. The
# projection nodes' names are disjoint from the identifiers, except `bobbin`, spelled as its entity's
# identifier (the leak shape a name-keyed membership reads). Each node binds, through its sources:
#   loom none · nBolt bolt · nThread bolt, thread · nFibre bolt, thread, fibre · bobbin bobbin ·
#   nTuft selvage, tuft · nMix bolt, thread, selvage (innermost thread and selvage)
# Each node holds one `swatch` item, its own name; a subtree route gathers `swatch` cells into the
# target's `bale` cell, whose terminal realizes the items as a list. `strayProjected` adds node nStray,
# whose sources bind bolt but whose scope the relation was never handed (its entities are unknown).
{
  genDelivery,
  aspects,
  genMerge,
  lib,
}:
let
  ent = x: "entity:${builtins.hashString "sha256" "esbvg-${x}"}";
  rec0 = parent: key: x: {
    inherit parent key;
    identity = ent x;
    marked = false;
    bindings = { };
  };
  containment = {
    bolt = rec0 null "warp" "bolt";
    thread = rec0 "bolt" "yarn" "thread";
    fibre = rec0 "thread" "ply" "fibre";
    bobbin = rec0 null "spindle" "bobbin";
    selvage = rec0 null "edge" "selvage" // {
      marked = true;
    };
    tuft = rec0 "selvage" "nap" "tuft";
  };
  suppliers = lib.mapAttrs' (x: e: lib.nameValuePair (ent x) { ${e.key} = "v-${x}"; }) containment;
  sources = {
    loom = { };
    nBolt.warp = ent "bolt";
    nThread = {
      warp = ent "bolt";
      yarn = ent "thread";
    };
    nFibre = {
      warp = ent "bolt";
      yarn = ent "thread";
      ply = ent "fibre";
    };
    bobbin.spindle = ent "bobbin";
    nTuft = {
      edge = ent "selvage";
      nap = ent "tuft";
    };
    nMix = {
      warp = ent "bolt";
      yarn = ent "thread";
      edge = ent "selvage";
    };
  };
  strays.nStray.warp = ent "bolt";
  cnf.keySemantics.swatch.category = "class";
  values =
    (genMerge.evalModuleTree { } [
      ((aspects.mkAspectSchema cnf).mkAspectModule { })
      {
        aspects = lib.mapAttrs' (n: _: lib.nameValuePair "s-${n}" { swatch.items = [ n ]; }) (
          sources // strays
        );
      }
    ]).config;
  relation =
    aspects.instancesFor cnf values.aspects
      {
        inherit suppliers containment;
        cuts = { };
      }
      (
        builtins.mapAttrs (n: src: {
          members = [ "s-${n}" ];
          sources = src;
        }) sources
      );
  projectOver =
    nodes: o:
    genDelivery.project ({ selectNodes = vs: vs.nodes; } // o) cnf (
      values // { nodes = builtins.mapAttrs (n: _: { aspects = [ "s-${n}" ]; }) nodes; }
    );
  projectWith = projectOver sources;
  projected = projectWith { instances = relation; };
  # `project` handed no relation: its default carries `containment = null` (P3)
  bare = projectWith { };
  strayProjected = projectOver (sources // strays) { instances = relation; };
  terminals = {
    swatch = _: null;
    bale =
      { modules, ... }:
      (lib.evalModules {
        modules = [
          {
            options.items = lib.mkOption {
              type = lib.types.listOf lib.types.str;
              default = [ ];
            };
          }
        ]
        ++ modules;
      }).config.items;
  };
  gather = from: {
    name = "gather";
    producer = "loom";
    site = "subtree-fixture";
    order = [ 0 ];
    inherit from;
    recipe.importsAt = [ ];
  };
  # A one-node route `p2/one` from `node` at declaration order `order`.
  one = order: node: {
    name = "one";
    producer = "p2";
    site = "subtree-fixture";
    inherit order;
    from = {
      class = "swatch";
      inherit node;
      select = "declared";
    };
    recipe.importsAt = [ ];
  };
  subtreeFrom = root: {
    class = "swatch";
    subtree = root;
    select = "declared";
  };
  forwardOf =
    {
      target,
      from,
      p ? projected,
    }:
    genDelivery.forward { routes.bale.${target} = [ (gather from) ]; } terminals p;
  # A bucket's routes, read through `realize` at `target`.
  realizeRoutes =
    target: rs:
    (genDelivery.realize { } terminals
      (genDelivery.forward { routes.bale.${target} = rs; } terminals projected).projected
    ).bale.${target};
  # One subtree route root → target, read through `realize`: the realized items, the open routes and the
  # withheld edges as `<entity>:<letter>:<marks>`.
  run =
    root: target:
    let
      f = forwardOf {
        inherit target;
        from = subtreeFrom root;
      };
    in
    {
      inherit (f) openRoutes;
      check = f.check;
      delivered = (genDelivery.realize { } terminals f.projected).bale.${target};
      withheld = map (
        w: "${w.route}|${w.node}:${w.label}:${lib.concatStringsSep "+" w.marks}"
      ) f.diagnostics.withheld;
    };
in
{
  inherit
    relation
    projected
    bare
    strayProjected
    terminals
    gather
    one
    realizeRoutes
    forwardOf
    subtreeFrom
    run
    ;
}
