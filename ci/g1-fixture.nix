# THE G1 FIXTURE — n hosts projected through `project`, every host's classes and element ids read.
# The `g1-per-node` cost cells in `tests-process-cells.nix` build its arguments from raw source, with
# an UNSPIED gen-scope: the spy wraps `resolve` per call, which would rebuild every bound resolution
# per receiver and hide what binding it once saves. It lives outside ./tests because every file there
# is a test module.
#   "s1": every host's members are [ web ]; web reaches a static diamond (web -> a, b -> c -> d) and
#         the parametric e@host (e -> f static, nested g@host). Facts constant in n (8 aspects).
#   "s2": s1 plus one static aspect o<host> per host (members [ web o<host> ]), so facts grow with n.
#   "s3": s2 with no parametric include (web -> a, b only) and no instance relation, so every host
#         takes the shared static reach and each o<host> is a facts vertex whose static reach is
#         resolved: the static resolution's applications grow with n. (An instance relation puts every
#         host on the per-node strata, which never reads the static reach.)
# `escape = true` returns the projection's own record (`nodes`, `occurrenceIds`) instead of the read.
{
  genDelivery,
  aspects,
  genMerge,
}:
{
  n,
  shape,
  escape ? false,
}:
let
  A = aspects;
  inherit (A) guard pred;
  cnf.keySemantics.T.category = "class";
  names = builtins.genList (i: "n${toString i}") n;
  own = x: "o${x}";
  parametric = shape != "s3";
  aspectDecls =
    (genMerge.evalModuleTree { } [
      { options.aspects = (A.mkAspectSchema cnf).mkAspectOption { }; }
      {
        aspects = {
          web.T.marks = [ "web" ];
          web.includes = [
            "a"
            "b"
          ]
          ++ (if parametric then [ "e" ] else [ ]);
          a.T.marks = [ "a" ];
          a.includes = [ "c" ];
          b.T.marks = [ "b" ];
          b.includes = [ "c" ];
          c.T.marks = [ "c" ];
          c.includes = [ "d" ];
          d.T.marks = [ "d" ];
          e = guard (pred.has "host") {
            T.marks = [ "e" ];
            description = "e";
            includes = [
              "f"
              "g"
            ];
          };
          f.T.marks = [ "f" ];
          g = guard (pred.has "host") {
            T.marks = [ "g" ];
            description = "g";
          };
        }
        // (
          if shape == "s1" then
            { }
          else
            builtins.listToAttrs (
              map (x: {
                name = own x;
                value.T.marks = [ (own x) ];
              }) names
            )
        );
      }
    ]).config.aspects;
  members = x: [ "web" ] ++ (if shape == "s1" then [ ] else [ (own x) ]);
  src = x: "entity:${builtins.hashString "sha256" x}";
  hosts = builtins.listToAttrs (
    map (x: {
      name = x;
      value.aspects = members x;
    }) names
  );
  rel =
    A.instancesFor cnf aspectDecls
      {
        suppliers = builtins.listToAttrs (
          map (x: {
            name = src x;
            value.host = x;
          }) names
        );
        containment = { };
      }
      (
        builtins.listToAttrs (
          map (x: {
            name = x;
            value = {
              members = members x;
              sources.host = src x;
            };
          }) names
        )
      );
  p =
    genDelivery.project
      (
        {
          selectNodes = v: v.hosts;
        }
        // (if parametric then { instances = rel; } else { })
      )
      cnf
      {
        aspects = aspectDecls;
        inherit hosts;
      };
  force = x: [
    (builtins.length p.nodes.${x}.classes.T)
    p.nodes.${x}.elementIds.T
  ];
  forced = map force names;
in
if escape then
  { inherit (p) nodes occurrenceIds; }
else
  builtins.deepSeq forced (builtins.hashString "sha256" (builtins.toJSON forced))
