{
  aspects,
  genDelivery,
  genMerge,
  ...
}:
let
  fixture = import ../placed-guard-collision-fixture.nix { inherit aspects genDelivery genMerge; };
in
{
  flake.tests.placed-guard-collision.test-each-guard-is-served = {
    expr = {
      p = fixture.classes "hp";
      q = fixture.classes "hq";
      pItems = builtins.length (fixture.membership "hp");
      qItems = builtins.length (fixture.membership "hq");
    };
    expected = {
      p = [ "G1" ];
      q = [ "G2" ];
      pItems = 2;
      qItems = 2;
    };
  };
}
