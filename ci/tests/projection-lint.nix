# Only the selected member changes. In both cases the poisoned definition is nested in the registry.
{ genDelivery, mkFixture, ... }:
let
  read =
    member:
    let
      fixture = mkFixture {
        cnf.keySemantics.src.category = "class";
        modules = [
          {
            config.aspects.good.src = { };
            config.aspects.other.deep.src = throw "nested class forced";
            config.hosts.h = {
              addr = "10.0.0.1";
              aspects = [ member ];
            };
          }
        ];
      };
      projection = genDelivery.project { selectNodes = v: v.hosts; } fixture.cnf fixture.values;
    in
    builtins.length projection.nodes.h.classes.src;
in
{
  flake.tests.projection-lint = {
    test-unreached-nested-class-stays-lazy = {
      expr = read "good";
      expected = 1;
    };
    test-reached-nested-class-is-read = {
      expr = (builtins.tryEval (read "other/deep")).success;
      expected = false;
    };
  };
}
