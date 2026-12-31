# THE OWN-COPIES FIXTURE: igloo (and, where asked, iceberg) over raw aspects, projected by gen-delivery.
# Shared by tests-error.nix's cells for den-hoag-3i3et Part C. It lives outside ./tests because every
# file there is a test module.
{
  genDelivery,
  aspects,
  genMerge,
}:
let
  t = genMerge.types;
  cnf.keySemantics.nixos.category = "class";
  src = n: "entity:${builtins.hashString "sha256" n}";
  ev =
    mods:
    (genMerge.evalModuleTree { } (
      [
        ((aspects.mkAspectSchema cnf).mkAspectModule { })
        {
          options.hosts = genMerge.mkOption {
            type = t.attrsOf t.raw;
            default = { };
          };
        }
      ]
      ++ mods
    )).config;
in
{
  # project hosts aspects: the projection of `hosts` (name -> member aspects) over `aspects`.
  project =
    hosts: as:
    let
      values = ev [
        {
          aspects = as;
          hosts = builtins.mapAttrs (_: m: { aspects = m; }) hosts;
        }
      ];
    in
    genDelivery.project {
      instances =
        aspects.instancesFor cnf values.aspects
          {
            suppliers = builtins.listToAttrs (
              map (h: {
                name = src h;
                value.host.name = h;
              }) (builtins.attrNames values.hosts)
            );
            containment = { };
            cuts = { };
          }
          (
            builtins.mapAttrs (h: v: {
              members = v.aspects;
              sources.host = src h;
            }) values.hosts
          );
      selectNodes = _: values.hosts;
    } cnf values;
}
