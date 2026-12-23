# `project.aspects` is gen-aspects' cnf-aware registry (`projectionFacts(...).registry`), never `flatten`:
# a declared value carrying `name` is not read as an aspect, and a throwing declared value is not forced.
# `test-named-values-are-still-readable` and `test-declared-throw-is-live` are the controls: the declared
# values are present in the registry's entries, and the throw is live when read.
{
  genDelivery,
  genMerge,
  mkFixture,
  aspects,
  ...
}:
let
  registry =
    value:
    let
      fixture = mkFixture {
        cnf.keySemantics = {
          chan.category = "channel";
          settings = {
            category = "facet";
            option = genMerge.mkOption {
              type = genMerge.types.raw;
              default = { };
            };
          };
        };
        modules = [
          {
            config.aspects.web = {
              chan = value;
              settings = value;
              "real/child".settings = value;
            };
          }
        ];
      };
    in
    (genDelivery.project { } fixture.cnf fixture.values).aspects;
  named = registry { name = "payload"; };
  poison = registry (throw "declared payload forced");
  names = r: (builtins.tryEval (builtins.attrNames r)).value;
  sortS = builtins.sort (a: b: a < b);
  # A raw tree (no aspect type): a declared channel value below a name-carrying structural child, which
  # an ancestor-masking walk forces.
  k3Cnf.keySemantics = {
    nixos.category = "class";
    chan.category = "channel";
  };
  k3Tree = {
    web = {
      name = "web";
      meta = {
        name = "m";
        chan = throw "k3-fired";
      };
      chan.name = "payload";
    };
  };
  # An ordinary nested tree with no declared value: the registry is `flatten`'s there.
  plain = mkFixture {
    cnf.keySemantics.nixos.category = "class";
    modules = [
      (
        { config, ... }:
        {
          config.aspects.top = {
            nixos.marks = [ "top" ];
            deeper.wf.nixos.marks = [ "wf" ];
          };
          config.aspects.igloo.includes = [ config.aspects.top ];
        }
      )
    ];
  };
  expectedNames = [
    "web"
    "web/real%2Fchild"
  ];
in
{
  flake.tests.projection-registry = {
    test-raw-registry-preserves-empty-and-escaped-segments = {
      expr =
        let
          values.aspects.chan = {
            name = "root";
            "".name = "child";
            "a/%2F".name = "escaped";
          };
          r = (genDelivery.project { } { keySemantics.chan.category = "channel"; } values).aspects;
        in
        [
          r.chan.name
          r."chan/".name
          r."chan/a%2F%252F".name
        ];
      expected = [
        "root"
        "child"
        "escaped"
      ];
    };
    test-declared-values-are-not-nodes = {
      expr = names named;
      expected = expectedNames;
    };
    test-named-values-are-still-readable = {
      expr = [
        named.web.chan.name
        named.web.settings.name
        named."web/real%2Fchild".settings.name
      ];
      expected = [
        "payload"
        "payload"
        "payload"
      ];
    };
    test-registry-does-not-force-declared-values = {
      expr = names poison;
      expected = expectedNames;
    };
    test-declared-key-below-a-name-carrying-child-is-skipped = {
      expr =
        let
          r = builtins.tryEval (
            sortS (builtins.attrNames (genDelivery.project { } k3Cnf { aspects = k3Tree; }).aspects)
          );
        in
        if r.success then r.value else "REFUSED";
      expected = [
        "web"
        "web/meta"
      ];
    };
    test-registry-is-flatten-on-an-ordinary-tree = {
      expr =
        let
          r = (genDelivery.project { } plain.cnf plain.values).aspects;
        in
        {
          names = sortS (builtins.attrNames r);
          equalToFlatten = builtins.attrNames r == builtins.attrNames (aspects.flatten plain.values.aspects);
        };
      expected = {
        names = [
          "igloo"
          "top"
          "top/deeper"
          "top/deeper/wf"
        ];
        equalToFlatten = true;
      };
    };
    test-declared-throw-is-live = {
      expr = map (k: (builtins.tryEval (builtins.seq poison.web.${k} null)).success) [
        "chan"
        "settings"
      ];
      expected = [
        false
        false
      ];
    };
  };
}
