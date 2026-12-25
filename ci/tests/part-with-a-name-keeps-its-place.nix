# A PART WRITTEN IN A FUNCTION'S LIST KEEPS ITS PLACE, ALSO WITH A `name` OF ITS OWN. It is an instance of its own where it reads more than
# the function around it, and named content is published as authored; without the depth every other part has, a terminal
# reads it first and it stands last. RED before: `o i`, and `r p o i` between two plain parts.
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
  mark = n: { nixos.marks = [ n ]; };
  cnf = {
    keySemantics.nixos.category = "class";
    nodeKinds = [
      "host"
      "user"
    ];
  };
  at = atWith [ ];
  atWith = readAt "ann";
  atHost = readAt "h1";
  # with aspect modules beside: what they define makes a named part content like any other, and its place stays
  readAt =
    node: aspectModules:
    let
      cnf' = cnf // { inherit aspectModules; };
    in
    includes:
    let
      values =
        (genMerge.evalModuleTree { } [
          ((aspects.mkAspectSchema cnf').mkAspectModule { })
          {
            options.nodes = genMerge.mkOption { type = t.attrsOf t.raw; };
            config.nodes.${node}.aspects = [ "main" ];
            config.aspects.main = guard (pred.has "host") (mark "o" // { inherit includes; });
          }
        ]).config;
      p = genDelivery.project {
        order = "preorder";
        selectNodes = v: v.nodes;
        instances =
          aspects.instancesFor cnf' values.aspects
            {
              suppliers.${src "host" "h1"}.host = "h1";
              suppliers.${src "user" "ann"}.user = "ann";
              containment = {
                h1 = {
                  parent = null;
                  key = "host";
                  identity = src "host" "h1";
                  marked = false;
                  bindings = { };
                };
                ann = {
                  parent = "h1";
                  key = "user";
                  identity = src "user" "ann";
                  marked = false;
                  bindings = { };
                };
              };
            }
            {
              ${node} = {
                members = [ "main" ];
                sources = {
                  host = src "host" "h1";
                }
                // (if node == "ann" then { user = src "user" "ann"; } else { });
              };
            };
      } cnf' values;
    in
    (genMerge.evalModuleTree { } (
      [ { options.marks = genMerge.mkOption { type = t.listOf t.str; default = [ ]; }; } ] ++ p.nodes.${node}.classes.nixos
    )).config.marks;
  part = more: guard (pred.has "user") (mark "i" // more);
in
{
  flake.tests.part-with-a-name-keeps-its-place.test-a-named-part-stands-where-it-is-written = {
    expr = {
      unnamed = at [ (part { }) ];
      named = at [ (part { name = "q"; }) ];
      keyed = at [ (part { key = "q"; }) ];
      between = at [
        (mark "p")
        (part { name = "q"; })
        (mark "r")
      ];
    };
    expected = {
      unnamed = [
        "i"
        "o"
      ];
      named = [
        "i"
        "o"
      ];
      keyed = [
        "i"
        "o"
      ];
      between = [
        "r"
        "i"
        "p"
        "o"
      ];
    };
  };
  # An unrelated module moves nothing, and one that writes into the aspect stands where it stands in nixpkgs. RED on the form that gave
  # such a part the module's content and still laid it deeper: `i r p o`.
  flake.tests.part-with-a-name-keeps-its-place.test-a-named-part-stays-beside-a-module = {
    expr =
      let
        list = [
          (mark "p")
          (part { name = "q"; })
          (mark "r")
        ];
        on = n: ({ name, ... }: { nixos.marks = genMerge.mkIf (name == n) [ "m" ]; });
      in
      {
        unrelated = atWith [ (on "nobody") ] list;
        writes = atWith [ (on "main") ] list;
      };
    expected = {
      unrelated = [
        "r"
        "i"
        "p"
        "o"
      ];
      writes = [
        "r"
        "i"
        "p"
        "o"
        "m"
      ];
    };
  };
  # The same at a host that hears its user: the part is his, one level below the node that reads it, and stands where it stands at a
  # node that binds both.
  flake.tests.part-with-a-name-keeps-its-place.test-a-named-part-keeps-its-place-at-a-host-that-hears-its-user = {
    expr =
      let
        list = [
          (mark "p")
          (part { name = "q"; })
          (mark "r")
        ];
        on = n: ({ name, ... }: { nixos.marks = genMerge.mkIf (name == n) [ "m" ]; });
      in
      {
        none = atHost [ ] list;
        unrelated = atHost [ (on "nobody") ] list;
        writes = atHost [ (on "main") ] list;
      };
    expected = {
      none = [
        "r"
        "i"
        "p"
        "o"
      ];
      unrelated = [
        "r"
        "i"
        "p"
        "o"
      ];
      writes = [
        "r"
        "i"
        "p"
        "o"
        "m"
      ];
    };
  };
}
