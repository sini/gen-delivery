{
  aspects,
  genDelivery,
  genMerge,
}:
let
  cnf = {
    nodeKinds = null;
    keySemantics.T.category = "class";
  };
  sch = aspects.mkAspectSchema cnf;
  ev =
    mods:
    (genMerge.evalModuleTree { } ([ { options.aspects = sch.mkAspectOption { }; } ] ++ mods))
    .config.aspects;
  g = n: aspects.guard (aspects.pred.has "host") { T.mark = n; };
  one = n: (ev [ { aspects.w.includes = [ (g n) ]; } ]).w;
  asp = ev [
    {
      aspects = {
        p = one "G1";
        q = one "G2";
        x.T.mark = "x";
      };
    }
  ];
  mem = {
    hp = [ "p" ];
    hq = [ "q" ];
    both = [
      "p"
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
        cuts = { };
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
    instances = rel;
    selectNodes =
      _:
      ls (n: {
        aspects = mem.${n};
      });
  } cnf { aspects = asp; };
  marks =
    module: if module ? mark then [ module.mark ] else builtins.concatMap marks (module.imports or [ ]);
in
{
  classes = n: builtins.concatMap marks (q.nodes.${n}.classes.T or [ ]);
  membership = n: builtins.attrNames q.membershipGraph.${n}.items;
}
