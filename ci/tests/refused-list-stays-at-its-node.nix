# ONE NODE'S LIST REFUSES, THE OTHERS ARE DELIVERED. Every node's edges stand in one graph, so a node whose list refuses is left out of what the
# others meet, by the name the relation gives it (`refused`), and refuses where it is read itself. RED before: both.
{
  genDelivery,
  aspects,
  genMerge,
  ...
}:
let
  t = genMerge.types;
  inherit (aspects) guard pred;
  src = kind: n: "${kind}:${builtins.hashString "sha256" "${kind}/${n}"}";
  cnf = {
    keySemantics.nixos.category = "class";
    nodeKinds = [ "host" ];
  };
  values =
    (genMerge.evalModuleTree { } [
      ((aspects.mkAspectSchema cnf).mkAspectModule { })
      {
        options.nodes = genMerge.mkOption { type = t.attrsOf t.raw; };
        config.nodes.h1.aspects = [ "bad" ];
        config.nodes.h2.aspects = [ "main" ];
        config.aspects.main = guard (pred.has "host") { nixos.marks = [ "main" ]; };
        config.aspects.bad = guard (pred.has "host") {
          nixos.marks = [ "bad" ];
          includes = throw "this list refuses";
        };
      }
    ]).config;
  instances =
    aspects.instancesFor cnf values.aspects
      {
        suppliers.${src "host" "h1"}.host = "h1";
        suppliers.${src "host" "h2"}.host = "h2";
        containment = { };
      }
      {
        h1 = {
          members = [ "bad" ];
          sources.host = src "host" "h1";
        };
        h2 = {
          members = [ "main" ];
          sources.host = src "host" "h2";
        };
      };
  p = genDelivery.project {
    order = "preorder";
    selectNodes = v: v.nodes;
    inherit instances;
  } cnf values;
  marks =
    n:
    let
      v = builtins.tryEval (
        (genMerge.evalModuleTree { } (
          [ { options.marks = genMerge.mkOption { type = t.listOf t.str; default = [ ]; }; } ] ++ p.nodes.${n}.classes.nixos
        )).config.marks
      );
    in
    if v.success then v.value else "refused";
in
{
  flake.tests.refused-list-stays-at-its-node.test-the-other-node-is-delivered = {
    expr = {
      h1 = marks "h1";
      h2 = marks "h2";
      named = builtins.attrNames instances.refused;
    };
    expected = {
      h1 = "refused";
      h2 = [ "main" ];
      named = [ "h1" ];
    };
  };
}
