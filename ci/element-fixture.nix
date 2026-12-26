# Inject the producer's published site while the standalone lock still predates the constructor.
{
  aspects,
  withAspects,
  genMerge,
}:
let
  cnf.keySemantics.c.category = "class";
  declared = cnf // {
    elementSemantics.activate = { };
  };
  native = aspects ? includeElement;
  values =
    (genMerge.evalModuleTree { } [
      ((aspects.mkAspectSchema (if native then declared else cnf)).mkAspectModule { })
      {
        aspects.a.includes =
          if native then
            [ (aspects.includeElement declared.elementSemantics "activate" (throw "unused payload")) ]
          else
            [ ];
        aspects.a.c = {
          mark = "a";
        };
        aspects.b.c = {
          mark = "b";
        };
      }
    ]).config;
  producer =
    if native then
      aspects
    else
      aspects
      // {
        includeElement =
          vocabulary: tag: payload:
          if vocabulary ? ${tag} && tag == "activate" then { inherit payload; } else throw "unknown tag";
        keyCategory = _: aspects.keyCategory cnf;
        projectionFacts =
          _: entries:
          let
            facts = aspects.projectionFacts cnf entries;
          in
          facts
          // {
            includeSitesOf = facts.includeSitesOf // {
              a = [
                {
                  kind = "element";
                  tag = "activate";
                  pos = [ 0 ];
                }
              ];
            };
          };
      };
  project =
    opts: members:
    (withAspects producer).project (
      {
        selectNodes = _: { n.aspects = members; };
      }
      // opts
    ) declared values;
  count = opts: members: builtins.length (project opts members).nodes.n.classes.c;
in
{
  inherit count project;
}
