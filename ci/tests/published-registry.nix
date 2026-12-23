# `project.aspects` is gen-aspects' cnf-aware registry (`projectionFacts(...).registry`), never a second walk:
# a declared value carrying `name` is not read as an aspect, and a throwing declared value is not forced.
# Each cell carries its control in the same fixture: `flatten` (no cnf) reads the declared values as aspects,
# the declared values stay readable through the registry entry, and the throw is live when read.
{
  genDelivery,
  genMerge,
  mkFixture,
  aspects,
  ...
}:
let
  sortS = builtins.sort (a: b: a < b);
  declaredCnf.keySemantics = {
    chan.category = "channel";
    settings = {
      category = "facet";
      option = genMerge.mkOption {
        type = genMerge.types.raw;
        default = { };
      };
    };
  };
  # `web` carries `value` at a declared channel, at a declared facet, and at a facet of a nested aspect.
  fixtureWith =
    value:
    mkFixture {
      cnf = declaredCnf;
      modules = [
        {
          config.aspects.web = {
            chan = value;
            settings = value;
            child.settings = value;
          };
        }
      ];
    };
  registryOf = f: (genDelivery.project { } f.cnf f.values).aspects;
  named = fixtureWith { name = "payload"; };
  poison = fixtureWith (throw "declared payload forced");
  names = r: (builtins.tryEval (builtins.attrNames r)).value;
  aspectNames = [
    "web"
    "web/child"
  ];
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
in
{
  flake.tests.published-registry = {
    test-a-name-carrying-declared-value-is-not-an-aspect = {
      expr = {
        registry = sortS (names (registryOf named));
        # Controls, same fixture: a walk without the cnf reads every declared value as an aspect, and
        # the registry entries still carry the declared values.
        flatten = sortS (builtins.attrNames (aspects.flatten named.values.aspects));
        readable = [
          (registryOf named).web.chan.name
          (registryOf named).web.settings.name
          (registryOf named)."web/child".settings.name
        ];
      };
      expected = {
        registry = aspectNames;
        flatten = [
          "web"
          "web/chan"
          "web/child"
          "web/child/settings"
          "web/settings"
        ];
        readable = [
          "payload"
          "payload"
          "payload"
        ];
      };
    };
    test-a-throwing-declared-value-is-not-forced = {
      expr = {
        registry = sortS (names (registryOf poison));
        # Control, same fixture: the throw is live when the declared value is read.
        live = map (k: (builtins.tryEval (builtins.seq (registryOf poison).web.${k} null)).success) [
          "chan"
          "settings"
        ];
      };
      expected = {
        registry = aspectNames;
        live = [
          false
          false
        ];
      };
    };
    test-a-declared-key-below-a-name-carrying-child-is-skipped = {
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
    test-the-registry-is-flatten-on-an-ordinary-tree = {
      expr =
        let
          r = registryOf plain;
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
  };
}
