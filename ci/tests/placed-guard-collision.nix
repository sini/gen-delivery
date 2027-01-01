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
  flake.tests.placed-guard-collision.test-incremental-walks-serve-isolated-guards = {
    expr =
      builtins.concatMap
        (
          order:
          let
            program =
              opts:
              import ../placed-guard-collision-fixture.nix (
                {
                  inherit
                    aspects
                    genDelivery
                    genMerge
                    order
                    ;
                }
                // opts
              );
            walks = reader: n: [
              (reader.walk n false)
              (reader.walk n true)
            ];
          in
          [
            (walks (program { }) "hp")
            (walks (program { shape = "inline"; }) "hq")
            (walks (program {
              shape = "named";
              via = true;
              cut = true;
            }) "both")
            (walks (program { localCut = true; }) "both")
          ]
        )
        [
          "shortlex"
          "preorder"
        ];
    expected = builtins.concatLists (
      builtins.genList (_: [
        [
          [ "G1" ]
          [ "G1" ]
        ]
        [
          [ "G2" ]
          [ "G2" ]
        ]
        [
          [ "G2" ]
          [ "G2" ]
        ]
        [
          [ "G2" ]
          [ "G2" ]
        ]
      ]) 2
    );
  };
}
