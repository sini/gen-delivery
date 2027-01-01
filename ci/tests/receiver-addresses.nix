{
  aspects,
  doorOver,
  genDelivery,
  genMerge,
  ...
}:
let
  f = import ../cuts-fixture.nix {
    inherit
      aspects
      doorOver
      genDelivery
      genMerge
      ;
  };
  names = [
    ""
    "r"
    "v"
    "vr"
    "vv"
    "r:v"
    "r\"v"
  ];
  declarations = builtins.listToAttrs (
    map (name: {
      inherit name;
      value = f.m ("saw-" + name);
    }) names
  );
  r = f.run {
    keyed = false;
    defs = [ declarations ];
    scopes.h = names;
  };
in
{
  flake.tests.receiver-addresses.test-vertex-names-do-not-meet-the-root = {
    expr = f.members r "h";
    expected = f.sort (map (name: "saw-" + name) names);
  };
}
