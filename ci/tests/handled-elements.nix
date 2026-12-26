{
  aspects,
  withAspects,
  genMerge,
  genDelivery,
  ...
}:
let
  fx = import ../element-fixture.nix { inherit aspects withAspects genMerge; };
  ack.handledElements.activate = true;
  refused = opts: !(builtins.tryEval (fx.count opts [ "a" ])).success;
  legacy =
    opts:
    let
      cnf.keySemantics.c.category = "class";
      values =
        (genMerge.evalModuleTree { } [
          ((aspects.mkAspectSchema cnf).mkAspectModule { })
          {
            aspects.a = {
              c.mark = "a";
              includes = [ { c.mark = "b"; } ];
            };
          }
        ]).config;
      p = genDelivery.project ({ selectNodes = _: { n.aspects = [ "a" ]; }; } // opts) cnf values;
    in
    {
      inherit (p.nodes.n) elementIds;
      count = builtins.length p.nodes.n.classes.c;
    };
in
{
  flake.tests.handled-elements = {
    test-legacy-empty = {
      expr = (legacy { }).count == 2 && legacy { } == legacy { handledElements = { }; };
      expected = true;
    };
    test-reached-only = {
      expr = [
        (fx.count { } [ "b" ])
        (fx.count ack [ "a" ])
        (fx.count (ack // { order = "preorder"; }) [ "a" ])
        (refused { })
        (refused { handledElements = { }; })
      ];
      expected = [
        1
        1
        1
        true
        true
      ];
    };
    test-no-unhandled-membership = {
      expr =
        map
          (
            opts:
            (builtins.tryEval (builtins.attrNames (fx.project opts [ "a" ]).occurrenceGraph.n.items)).success
          )
          [
            { }
            ack
          ];
      expected = [
        false
        true
      ];
    };
    test-checked-at-option = {
      expr =
        map (handledElements: !(builtins.tryEval (fx.project { inherit handledElements; } [ ])).success)
          [
            { unknown = true; }
            { activate = false; }
            { activate = throw "invalid"; }
            1
          ];
      expected = [
        true
        true
        true
        true
      ];
    };
  };
}
