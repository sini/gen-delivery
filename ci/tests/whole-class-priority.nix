# A PRIORITY ON A WHOLE CLASS RANKS WHAT ONE ASPECT SAYS OF THE CLASS, AND ENDS THERE. A function of the user has one
# instance for each user, and they meet first at the host that receives them, so they are ranked there. Host `h` has
# the users `ann` and `bob`, and `y` is another aspect with an ordinary mark.
#
# Each row is the marks of one module evaluation over everything the node is delivered, on gen-merge and on nixpkgs.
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
    mkDefault
    mkForce
    mkIf
    mkMerge
    mkOverride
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
  # everything beside the definition of `x`: what the host and ann's own scope list
  run =
    {
      x,
      placed ? { },
      others ? { },
      members ? [
        "x"
        "y"
      ],
    }:
    F.run {
      defs = [
        { y = m "y"; }
      ]
      ++ (if builtins.isFunction x then [ ] else [ { inherit x; } ])
      ++ [ others ];
      fns = if builtins.isFunction x then { inherit x; } else { };
      inherit placed;
      nodeKinds = [
        "host"
        "user"
      ];
      scopes = {
        h = { inherit members; };
        ann = {
          inherit members;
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
  };
  terminals = {
    gm = modules: (genMerge.evalModuleTree { } modules).config;
    np = modules: (lib.evalModules { inherit modules; }).config;
  };
  optionsOf = {
    gm = options genMerge.mkOption genMerge.types;
    np = options lib.mkOption lib.types;
  };
  on =
    t: field: r: n:
    F.try (
      let
        v =
          (terminals.${t} ([ { options = optionsOf.${t}; } ] ++ r.projected.nodes.${n}.classes.T)).${field};
      in
      if builtins.isList v then words (F.sort v) else v
    );
  # one text where both terminals agree
  reading =
    field: r: n:
    if on "gm" field r n == on "np" field r n then
      on "gm" field r n
    else
      {
        gm = on "gm" field r n;
        np = on "np" field r n;
      };
  marks = reading "marks";
  at = program: lib.genAttrs [ "h" "ann" ] (marks (run program));
  # a function of the user that says `p` of ann's value and nothing of bob's
  annSays =
    p:
    { user, ... }:
    {
      T = (if user == "ann" then p else lib.id) (of user);
    };
  named = value: {
    x = { host, ... }: inc [ ({ name = "o"; } // value) ];
  };
in
{
  flake.tests.whole-class-priority = {
    # RED the values delivered as the relation publishes them: `force` and `seventy` are `ann`, without `y`.
    # RED the priority taken off and nothing ranked: `force` is `ann bob y`.
    test-the-users-of-one-function-rank-at-their-host = {
      expr = {
        force = at { x = annSays mkForce; };
        default = at { x = annSays mkDefault; };
        seventy = at { x = annSays (mkOverride 70); };
        alike = at { x = { user, ... }: { T = mkForce (of user); }; };
        weaker = at {
          x =
            { user, ... }:
            {
              T = (if user == "ann" then mkOverride 70 else mkForce) (of user);
            };
        };
        merged = at {
          x =
            { user, ... }:
            {
              T = mkMerge [
                (mkIf (user == "ann") (mkForce (of "forced")))
                (of user)
              ];
            };
        };
      };
      expected = {
        force = {
          h = "ann y";
          ann = "ann y";
        };
        default = {
          h = "bob y";
          ann = "ann y";
        };
        seventy = {
          h = "ann y";
          ann = "ann y";
        };
        alike = {
          h = "ann bob y";
          ann = "ann y";
        };
        weaker = {
          h = "bob y";
          ann = "ann y";
        };
        merged = {
          h = "forced y";
          ann = "forced y";
        };
      };
    };

    # An option that takes one value. RED nothing ranked: REFUSED, two definitions of one priority.
    test-the-stronger-user-sets-a-single-value = {
      expr = reading "text" (run {
        x =
          { user, ... }:
          {
            T = (if user == "ann" then mkForce else lib.id) { text = user; };
          };
      }) "h";
      expected = "ann";
    };

    # CONTROL: on an option inside the class, a priority is the host's.
    test-a-priority-on-an-option-acts-at-the-host = {
      expr = at {
        x =
          { user, ... }:
          {
            T.marks = if user == "ann" then mkForce [ "ann" ] else [ "bob" ];
          };
      };
      expected = {
        h = "ann";
        ann = "ann";
      };
    };

    # A function in an aspect's list is a definition of its own: it ranks with its own instances, and neither with the
    # aspect it stands in nor with the function beside it.
    # RED the instances ranked by aspect alone: `h` is gone, and so is `second-bob`.
    test-a-function-in-a-list-ranks-with-itself = {
      expr = marks (run {
        x =
          { host, ... }:
          m "holder"
          // inc [
            (
              { user, ... }:
              {
                T = (if user == "ann" then mkForce else lib.id) (of "first-${user}");
              }
            )
            ({ user, ... }: m "second-${user}")
          ];
      }) "h";
      expected = "first-ann holder second-ann second-bob y";
    };

    # Named content keeps its value, since its value is its name, and its class priority ends where it is delivered.
    # RED the decision of the content alone (`hasClassContent`): each row is `p` or `y`.
    test-named-content-in-a-function = {
      expr = builtins.mapAttrs (_: v: marks (run (named v)) "h") {
        force.T = mkForce (of "p");
        default.T = mkDefault (of "p");
        condition.T = mkMerge [ (mkIf true (mkForce (of "p"))) ];
        merged.T = mkMerge [
          (mkForce (of "p"))
          (of "q")
        ];
        below = inc [ { T = mkForce (of "p"); } ];
        belowAName = inc [
          {
            name = "q";
            T = mkForce (of "p");
          }
        ];
      };
      expected = {
        force = "p y";
        default = "p y";
        condition = "p y";
        merged = "p y";
        below = "p y";
        belowAName = "p y";
      };
    };

    # What nobody asks for stays unread: the value of a user who is outranked, a condition in named content that says
    # no priority, and the priority of an aspect with nothing to rank.
    # RED `own i` forced through its module for the ranking: `outranked`.
    test-what-ranks-nothing-is-not-read = {
      expr = {
        outranked = marks (run {
          x =
            { user, ... }:
            {
              T = if user == "ann" then mkForce (of "ann") else { marks = throw "bob"; };
            };
        }) "h";
        # on gen-merge alone: nixpkgs takes no property for a module
        condition = on "gm" "marks" (run (named {
          T = mkMerge [
            (of "p")
            (mkIf (throw "condition") { text = "t"; })
          ];
        })) "h";
        alone = marks (run {
          x = annSays mkForce;
          others.z = aspects.guard (aspects.pred.has "host") { T = mkOverride (throw "priority") (of "z"); };
          members = [
            "x"
            "z"
          ];
        }) "h";
      };
      expected = {
        outranked = "ann y";
        condition = "p y";
        alone = "ann z";
      };
    };

    # The lists of one class stay positional: an instance that is outranked delivers an empty module.
    test-the-lists-stay-positional = {
      expr =
        let
          p = (run { x = annSays mkForce; }).projected;
        in
        map builtins.length [
          p.nodes.h.classes.T
          p.nodes.h.elementIds.T
          p.instanceIds.h.T
        ];
      expected = [
        3
        3
        3
      ];
    };
  };
}
