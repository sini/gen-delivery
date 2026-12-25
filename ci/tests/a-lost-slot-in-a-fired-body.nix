# A CLASS FUNCTION IN THE LIST OF A FIRED BODY, WHERE THE BODY'S CLASS VALUE HAS NO SLOT FOR IT: the slot was forced away, or the list came
# without the class value. Which of the two can't be told there, so the class is refused by name. RED before: the evaluation stopped at a
# missing attribute, which nothing can catch. CONTROLS: with its slot the function stands in it, and beside no class value it is delivered.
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
  mark = n: { marks = [ n ]; };
  cnf = {
    nodeKinds = [
      "host"
      "user"
    ];
    keySemantics.nixos.category = "class";
  };
  lifted = guard (pred.has "user") {
    nixos = {
      __lift = "slot:one";
      __functionArgs = { };
      __functor = _: _: mark "h";
    };
  };
  at =
    body:
    let
      values =
        (genMerge.evalModuleTree { } [
          ((aspects.mkAspectSchema cnf).mkAspectModule { })
          { aspects.main = guard (pred.has "host") body; }
        ]).config;
      p = genDelivery.project {
        order = "preorder";
        selectNodes = _: { ann.aspects = [ "main" ]; };
        instances =
          aspects.instancesFor cnf values.aspects
            {
              suppliers.${src "host" "h1"}.host = "h1";
              suppliers.${src "user" "ann"}.user = "ann";
              containment = { };
            }
            {
              ann = {
                members = [ "main" ];
                sources = {
                  host = src "host" "h1";
                  user = src "user" "ann";
                };
              };
            };
      } cnf values;
      r =
        builtins.tryEval
          (genMerge.evalModuleTree { } (
            [
              {
                options.marks = genMerge.mkOption {
                  type = t.listOf t.str;
                  default = [ ];
                };
              }
            ]
            ++ p.nodes.ann.classes.nixos
          )).config.marks;
    in
    if r.success then r.value else "refused";
in
{
  flake.tests.a-lost-slot-in-a-fired-body.test-its-class-is-refused-by-name = {
    expr = {
      lost = at {
        nixos = mark "a";
        includes = [ lifted ];
      };
      # inside an unnamed element of the body
      below = at {
        nixos = mark "a";
        includes = [
          {
            nixos = mark "b";
            includes = [ lifted ];
          }
        ];
      };
      slot = at {
        nixos.key = "slot:one";
        includes = [ lifted ];
      };
      noClassValue = at { includes = [ lifted ]; };
    };
    expected = {
      lost = "refused";
      below = "refused";
      slot = [ "h" ];
      noClassValue = [ "h" ];
    };
  };
}
