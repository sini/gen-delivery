{
  aspects,
  genDelivery,
  genMerge,
  order ? "shortlex",
  shape ? "flat",
  via ? false,
  through ? false,
  localCut ? false,
  cut ? false,
}:
let
  cnf = {
    nodeKinds = null;
    keySemantics = {
      T.category = "class";
    }
    // (if cut || localCut then { without.category = "cut"; } else { });
  };
  sch = aspects.mkAspectSchema cnf;
  ev =
    mods:
    (genMerge.evalModuleTree { } ([ { options.aspects = sch.mkAspectOption { }; } ] ++ mods))
    .config.aspects;
  g = n: aspects.guard (aspects.pred.has "host") { T.mark = n; };
  placed =
    n:
    {
      flat = [ (g n) ];
      inline = [ { includes = [ (g n) ]; } ];
      named = [
        {
          name = "v";
          includes = [ (g n) ];
        }
      ];
    }
    .${shape};
  one = n: (ev [ { aspects.w.includes = placed n; } ]).w;
  asp = ev [
    {
      aspects = {
        p = one "G1";
        q = one "G2";
        x.T.mark = "x";
        via.includes = [ "p" ];
        fn = aspects.guard (aspects.pred.has "host") {
          includes = [
            "p"
            "q"
          ];
        };
        cutter = {
          without = [ "p" ];
          includes = [
            "q"
            "via"
          ];
        };
      };
    }
  ];
  mem = {
    hp = [ "p" ];
    hq = [ "q" ];
    both =
      if through then
        [ "fn" ]
      else if localCut then
        [ "cutter" ]
      else
        [
          (if via then "via" else "p")
          "q"
        ];
    none = [ "x" ];
  };
  src = n: "entity:${builtins.hashString "sha256" n}";
  names = builtins.attrNames mem;
  ls =
    f:
    builtins.listToAttrs (
      map (n: {
        name = n;
        value = f n;
      }) names
    );
  rel =
    aspects.instancesFor cnf asp
      {
        cuts = if cut then { both = [ "p" ]; } else { };
        suppliers = builtins.listToAttrs (
          map (n: {
            name = src n;
            value.host = n;
          }) names
        );
        containment = ls (n: {
          parent = null;
          key = "host";
          identity = src n;
          marked = false;
          bindings = { };
        });
      }
      (
        ls (n: {
          members = mem.${n};
          sources.host = src n;
        })
      );
  q = genDelivery.project {
    inherit order;
    instances = rel;
    selectNodes =
      _:
      ls (n: {
        aspects = mem.${n};
      });
  } cnf { aspects = asp; };
  marks =
    module: if module ? mark then [ module.mark ] else builtins.concatMap marks (module.imports or [ ]);
  follow =
    graph: step:
    builtins.genericClosure {
      startSet = map (key: { inherit key; }) graph.roots;
      operator = x: map (key: { inherit key; }) (step x.key).successors;
    };
  walk =
    name: occurrence:
    let
      graph = q.membershipGraph.${name};
      step = if occurrence then graph.occurrenceAt else graph.itemAt;
    in
    builtins.concatMap (
      { key }:
      marks ((graph.itemAt (if occurrence then (step key).item else key)).entry.T or { })
    ) (follow graph step);
in
{
  inherit walk;
  classes = n: builtins.concatMap marks (q.nodes.${n}.classes.T or [ ]);
  membership = n: builtins.attrNames q.membershipGraph.${n}.items;
}
