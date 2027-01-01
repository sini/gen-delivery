# AN INNER FUNCTION THAT IS AN INSTANCE OF ITS OWN, below a holder that has one instance for each user. Host `h` has the
# users `ann` and `bob`; ann holds the bobbins `silk` and `flax`, bob holds `wool`. `x` is a function of the user, and
# the function in its list asks for a bobbin, which `x` does not take. `y` is another aspect with an ordinary mark.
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
  inherit (lib) mkDefault mkForce;
  of = n: { marks = [ n ]; };
  src = n: "entity:${builtins.hashString "sha256" n}";
  kindOf = {
    h = "host";
    ann = "user";
    bob = "user";
    silk = "bobbin";
    flax = "bobbin";
    wool = "bobbin";
  };
  parentOf = {
    h = null;
    ann = "h";
    bob = "h";
    silk = "ann";
    flax = "ann";
    wool = "bob";
  };
  sourcesOf =
    n:
    {
      ${kindOf.${n}} = src n;
    }
    // lib.optionalAttrs (parentOf.${n} != null) (sourcesOf parentOf.${n});
  members = [
    "x"
    "y"
  ];
  run =
    x:
    let
      door = doorOver { inherit x; };
      cnf = {
        nodeKinds = [
          "host"
          "user"
          "bobbin"
        ];
        keySemantics.T.category = "class";
        inherit (door) ref;
      };
      values =
        (genMerge.evalModuleTree { } [
          ((aspects.mkAspectSchema cnf).mkAspectModule { })
          { aspects.y.T = of "y"; }
          { aspects = door.nodes; }
        ]).config;
    in
    genDelivery.project {
      selectNodes =
        _:
        lib.genAttrs [ "h" "ann" "bob" ] (_: {
          aspects = members;
        });
      instances =
        aspects.instancesFor cnf values.aspects
          {
            suppliers = lib.mapAttrs' (n: kind: lib.nameValuePair (src n) { ${kind} = n; }) kindOf;
            containment = lib.mapAttrs (n: key: {
              inherit key;
              parent = parentOf.${n};
              identity = src n;
              marked = false;
              bindings = { };
            }) kindOf;
            cuts = { };
          }
          (
            lib.genAttrs [ "h" "ann" "bob" ] (n: {
              inherit members;
              sources = sourcesOf n;
            })
          );
    } cnf values;
  options = E: T: {
    marks = E {
      type = T.listOf T.str;
      default = [ ];
    };
  };
  terminals = {
    gm =
      modules:
      (genMerge.evalModuleTree { } (
        [ { options = options genMerge.mkOption genMerge.types; } ] ++ modules
      )).config;
    np =
      modules:
      (lib.evalModules { modules = [ { options = options lib.mkOption lib.types; } ] ++ modules; })
      .config;
  };
  read =
    x:
    lib.genAttrs [ "h" "ann" "bob" ] (
      n:
      let
        on =
          t: lib.concatStringsSep " " (lib.naturalSort (terminals.${t} (run x).nodes.${n}.classes.T).marks);
      in
      if on "gm" == on "np" then
        on "gm"
      else
        {
          gm = on "gm";
          np = on "np";
        }
    );
  # a function of the bobbin that says `p` of one of them
  says =
    p: one:
    { user, bobbin, ... }:
    {
      T = (if bobbin == one then p else lib.id) (of bobbin);
    };
  below = f: { user, ... }: { includes = [ f ]; };
in
{
  # Each user's instance of `x` is a holder of its own, and what its list brings is that holder's content: within ann the
  # force drops `flax`, and bob's `wool` stands beside ann's `silk`. RED the instances of the inner function ranked
  # together whoever holds them: `h` is `silk y` and `flax silk y`.
  flake.tests.an-inner-function-of-each-user.test-it-ranks-below-its-own-holder = {
    expr = {
      none = read (below (says lib.id "silk"));
      force = read (below (says mkForce "silk"));
      default = read (below (says mkDefault "wool"));
    };
    expected = {
      none = {
        h = "flax silk wool y";
        ann = "flax silk y";
        bob = "wool y";
      };
      force = {
        h = "silk wool y";
        ann = "silk y";
        bob = "wool y";
      };
      default = {
        h = "flax silk wool y";
        ann = "flax silk y";
        bob = "wool y";
      };
    };
  };

  # A function of the host is one holder for both users, so there every instance ranks with every other.
  flake.tests.an-inner-function-of-each-user.test-below-the-host-all-rank-together = {
    expr = read ({ host, ... }: { includes = [ (says mkForce "silk") ]; });
    expected = {
      h = "silk y";
      ann = "silk y";
      bob = "wool y";
    };
  };

  # An inner function that reads only what its holder takes is content of the holder, as if it were written there.
  flake.tests.an-inner-function-of-each-user.test-one-that-asks-for-nothing-more-is-content =
    let
      forced = user: {
        T = (if user == "ann" then mkForce else lib.id) (of user);
      };
    in
    {
      expr = {
        function = read (below ({ user, ... }: forced user));
        written = read ({ user, ... }: { includes = [ (forced user) ]; });
      };
      expected = lib.genAttrs [ "function" "written" ] (_: {
        h = "ann bob y";
        ann = "ann y";
        bob = "bob y";
      });
    };
}
