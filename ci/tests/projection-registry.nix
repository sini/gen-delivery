{
  genDelivery,
  genMerge,
  mkFixture,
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
