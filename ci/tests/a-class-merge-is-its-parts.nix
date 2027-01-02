# A `mkMerge` AT A CLASS MEANS ITS PARTS, wherever it is written: in the aspect, a function, a guard, a list or named
# content. nixpkgs takes no merge for a module, so an applied one is handed on as its parts. A condition stays on the
# part that it stands over, unread. Host `h` has the user `ann`; `y` is another aspect with an ordinary mark.
#
# Each row is the marks of one module evaluation over everything the host is delivered, on gen-merge and on nixpkgs.
{
  aspects,
  doorOver,
  genDelivery,
  genMerge,
  nixpkgs,
  ...
}:
let
  inherit (nixpkgs) lib;
  inherit (lib)
    mkForce
    mkIf
    mkMerge
    ;
  F = import ../cuts-fixture.nix {
    inherit
      aspects
      doorOver
      genDelivery
      genMerge
      ;
  };
  inherit (F) inc m words;
  of = n: { marks = [ n ]; };
  fn = v: { lib, ... }: v;
  run =
    x:
    F.run {
      defs = [ { y = m "y"; } ] ++ (if builtins.isFunction x then [ ] else [ { inherit x; } ]);
      fns = if builtins.isFunction x then { inherit x; } else { };
      nodeKinds = [
        "host"
        "user"
      ];
      scopes = {
        h.members = [
          "x"
          "y"
        ];
        ann = {
          members = [
            "x"
            "y"
          ];
          host = "h";
          user = true;
        };
      };
    };
  options = E: T: {
    marks = E {
      type = T.listOf T.str;
      default = [ ];
    };
    text = E {
      type = T.str;
      default = "-";
    };
    on = E {
      type = T.bool;
      default = false;
    };
    meta.tag = E {
      type = T.str;
      default = "-";
    };
  };
  hosts = {
    gm =
      modules:
      genMerge.evalModuleTree { } (
        [ { options = options genMerge.mkOption genMerge.types; } ] ++ modules
      );
    np =
      modules:
      lib.evalModules { modules = [ { options = options lib.mkOption lib.types; } ] ++ modules; };
  };
  # `value` of what the host itself came to, at the place `x` is written
  hostOf =
    term: place: value:
    let
      r = hosts.${term} (run (place (value r.config))).projected.nodes.h.classes.T;
    in
    r;
  on =
    term: read: place: value:
    F.try (read (hostOf term place value));
  # one answer where both agree
  both =
    read: place: value:
    let
      gm = on "gm" read place value;
      np = on "np" read place value;
    in
    if gm == np then gm else { inherit gm np; };
  marks = r: words (F.sort r.config.marks);
  places = {
    aspect = v: { T = v; };
    function = v: { host, ... }: { T = v; };
    userFunction =
      v:
      { user, ... }:
      {
        T = if user == "ann" then v else { };
      };
    guard = v: aspects.guard (aspects.pred.has "host") { T = v; };
    inline = v: { host, ... }: inc [ { T = v; } ];
    named =
      v:
      { host, ... }:
      inc [
        {
          name = "o";
          T = v;
        }
      ];
  };
  applied = removeAttrs places [ "aspect" ];
  p = of "p";
  q = of "q";
in
{
  flake.tests.a-class-merge-is-its-parts = {
    # RED the merge handed on as it is written: on nixpkgs every row outside `aspect` is REFUSED, and on gen-merge each
    # with a part that is more than plain settings. RED one merge as the module's `config`: the same rows on both.
    test-every-spelling-gives-the-parts =
      let
        rows = {
          plain = mkMerge [
            p
            q
          ];
          one = mkMerge [ p ];
          empty = mkMerge [ ];
          nested = mkMerge [
            (mkMerge [ p ])
            (mkMerge [ ])
            q
          ];
          condition = mkMerge [
            p
            (mkIf true q)
            (mkIf false (of "off"))
          ];
          underACondition = mkIf true (mkMerge [
            p
            (fn q)
          ]);
          off = mkIf false (mkMerge [
            p
            (fn q)
          ]);
          function = mkMerge [
            (fn p)
            (mkIf true (fn q))
            (mkIf false (fn (of "off")))
          ];
          imports = mkMerge [
            { imports = [ p ]; }
            (mkIf true { imports = [ (fn q) ]; })
            (mkIf false { imports = [ (throw "off") ]; })
          ];
          options = mkMerge [
            {
              options.z = lib.mkOption { default = 1; };
              config = p;
            }
            (mkIf true { config = q; })
          ];
          labelled = mkMerge [
            (p // { _file = "own.nix"; })
            (mkIf true (q // { _file = "own.nix"; }))
          ];
        };
      in
      {
        expr = lib.mapAttrs (_: place: lib.mapAttrs (_: value: both marks place (_: value)) rows) places;
        expected = lib.mapAttrs (
          _: _:
          lib.mapAttrs (_: _: "p q y") rows
          // {
            one = "p y";
            empty = "y";
            off = "y";
          }
        ) places;
      };

    # The parts below a priority too: the priority ends at the aspect and a module under it is a module.
    # RED `asModule` with the merge as `config`: REFUSED.
    test-a-forced-merge-gives-its-parts = {
      expr = lib.mapAttrs (
        _: place:
        both marks place (
          _:
          mkForce (mkMerge [
            (fn p)
            { imports = [ q ]; }
          ])
        )
      ) applied;
      expected = lib.mapAttrs (_: _: "p q y") applied;
    };

    # A condition may ask what the host itself came to, over settings and over a module function.
    # RED the condition decided where the class is delivered: infinite recursion.
    test-a-condition-may-ask-the-host = {
      expr = lib.mapAttrs (
        _: place:
        both marks place (
          host:
          mkMerge [
            { on = true; }
            (mkIf host.on p)
            (mkIf host.on (fn q))
            (mkIf host.on { config = of "r"; })
          ]
        )
      ) applied;
      expected = lib.mapAttrs (_: _: "p q r y") applied;
    };

    # A `meta` beside settings is a setting, and beside `config` one more definition of it: it stays under the part's
    # condition, which may ask the host, bare and below a priority.
    # RED `meta` counted as structure: the condition is decided where the class is delivered, infinite recursion.
    test-a-condition-over-meta-may-ask-the-host = {
      expr = lib.mapAttrs (
        _: place:
        lib.mapAttrs
          (
            _: rank:
            both
              (r: {
                marks = marks r;
                inherit (r.config.meta) tag;
              })
              place
              (
                host:
                rank (mkMerge [
                  ({ on = true; } // p)
                  (mkIf host.on (q // { meta.tag = "m"; }))
                  (mkIf host.on {
                    config = of "r";
                    meta = { };
                  })
                ])
              )
          )
          {
            bare = v: v;
            forced = mkForce;
          }
      ) applied;
      expected = lib.mapAttrs (
        _: _:
        let
          r = {
            marks = "p q r y";
            tag = "m";
          };
        in
        {
          bare = r;
          forced = r;
        }
      ) applied;
    };

    # A condition over `meta` that throws, and that nobody asks for, leaves everything else of the host.
    # RED `meta` counted as structure: every row is REFUSED.
    test-a-condition-over-meta-stays-unread = {
      expr = lib.mapAttrs (
        _: place:
        both marks place (
          _:
          mkMerge [
            p
            (mkIf (throw "condition") { meta.tag = "m"; })
            (mkIf (throw "condition") {
              config = { };
              meta.tag = "m";
            })
          ]
        )
      ) applied;
      expected = lib.mapAttrs (_: _: "p y") applied;
    };

    # A condition that refuses stops the option it stands on and no other.
    test-a-condition-nobody-asks-for-stays-unread = {
      expr = lib.mapAttrs (
        _: place:
        both marks place (
          _:
          mkMerge [
            p
            (mkIf (throw "condition") { text = "t"; })
            (mkIf (throw "condition") (fn {
              text = "t";
            }))
          ]
        )
      ) applied;
      expected = lib.mapAttrs (_: _: "p y") applied;
    };

    # A part that is null beside one that is not is refused, as in the aspect itself, and `tryEval` catches it.
    # RED the null handed on: an abort on nixpkgs.
    test-a-null-part-is-refused = {
      expr = lib.mapAttrs (
        _: place:
        both marks place (
          _:
          mkMerge [
            null
            p
          ]
        )
      ) places;
      expected = lib.mapAttrs (_: _: "REFUSED") places;
    };

    # An error names the place that the merge was written at, as for a plain value, and a part's own file where it has one.
    # RED the merge handed on without a label: `<unknown-file>`.
    test-the-parts-say-where-they-were-written = {
      expr = lib.mapAttrs (
        _: place:
        both (r: F.sort r.options.marks.files) place (
          _:
          mkMerge [
            p
            (mkIf true (fn q))
            (of "r" // { _file = "own.nix"; })
          ]
        )
      ) (removeAttrs applied [ "userFunction" ]);
      expected =
        let
          at = place: [
            "<unknown-file>, via option x.${place}T"
            "<unknown-file>, via option x.${place}T"
            "<unknown-file>, via option y.T"
            "own.nix"
          ];
        in
        {
          function = at "";
          guard = at "";
          inline = at "includes.0.";
          named = at "includes.o.";
        };
    };
  };
}
