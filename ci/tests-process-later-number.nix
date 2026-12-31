# TWO PROCESS CELLS, in a file of their own, since an attribute added to `tests-process-cells.nix` is a thunk of
# every cell in it. The number of a copy that waits for a comparison that fails: a failure nothing catches leaves
# its trace on stderr, where `tests-process.nix` reads the text beside it. And the cost of `n` derivations of one
# output path, each inside the last, below a cut.
{
  arm,
  n,
  libSrc,
  genPreludeSrc,
  genIdentitySrc,
  genGraphSrc,
  genAlgebraSrc,
  genScopeSrc,
  genTypesSrc,
  genMemoSrc,
  genMergeSrc,
  genSchemaSrc,
  genAspectsSrc,
  genAspectsAlgebraSrc,
  ...
}:
let
  prelude = import "${genPreludeSrc}/lib";
  identity = import "${genIdentitySrc}/lib";
  algebra = import "${genAlgebraSrc}/lib";
  graph = import "${genGraphSrc}/lib" { inherit prelude; };
  scope = import "${genScopeSrc}/lib" {
    inherit
      algebra
      graph
      identity
      prelude
      ;
  };
  genMerge = import "${genMergeSrc}/lib" {
    inherit prelude scope;
    types = import "${genTypesSrc}/lib" { inherit algebra identity prelude; };
    memo = import "${genMemoSrc}/lib" { inherit graph prelude; };
  };
  aspectsAlgebra = import "${genAspectsAlgebraSrc}/lib";
  aspects = import "${genAspectsSrc}/lib" {
    inherit prelude identity;
    algebra = aspectsAlgebra;
    merge = genMerge;
    schema = import "${genSchemaSrc}/lib" {
      inherit
        algebra
        graph
        identity
        prelude
        ;
      merge = genMerge;
    };
  };
  deps = {
    inherit aspects genMerge;
    genDelivery = import libSrc {
      inherit
        algebra
        aspects
        graph
        identity
        prelude
        scope
        ;
    };
    doorOver = import "${genAspectsSrc}/ci/fixtures/closure-door.nix" {
      inherit aspects;
      T = aspectsAlgebra.term identity.hashIdentity;
    };
  };
  fixture = import ./asked-alone-fixture.nix deps;
  cuts = import ./cuts-fixture.nix deps;
in
{
  later-number = builtins.stringLength fixture.lastNumber;
  # the same number where the two values have names of their own
  later-number-two-names =
    (fixture.answers "laterTwoNames" (fixture.program "laterTwoNames" "unreadable")).own.q;
  # the innermost holds what is cut, and the host has the first alone
  nested-repeat =
    let
      derivation = includes: {
        name = "d";
        type = "derivation";
        outPath = "/d";
        T.marks = [ "d" ];
        inherit includes;
      };
      r = cuts.run {
        scopes.h = [ "a" ];
        defs = [
          {
            a = {
              without = [ "x" ];
              includes = builtins.foldl' (inner: _: [ (derivation inner) ]) [ "x" ] (
                builtins.genList (i: i) (builtins.fromJSON n)
              );
            };
            x = cuts.m "x";
          }
        ];
      };
    in
    builtins.length r.projected.nodes.h.classes.T;
}
.${arm}
