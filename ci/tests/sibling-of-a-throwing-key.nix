# A key of an aspect that throws refuses whoever reaches that aspect, and no other node. A node that asks for a
# healthy nested aspect beside the key does not reach it: whether a nested aspect is inline content is asked of
# its id (`isAnon`), never by opening its parent's list. Under a `providerPrefix` the id carries the origin.
{
  genDelivery,
  aspects,
  genMerge,
  ...
}:
let
  class = {
    keySemantics.nixos.category = "class";
  };
  t = genMerge.types;
  marksOf =
    cnf: ed: members:
    let
      values =
        (genMerge.evalModuleTree { } [
          ((aspects.mkAspectSchema cnf).mkAspectModule { })
          { options.hosts = genMerge.mkOption { type = t.attrsOf t.raw; }; }
          {
            hosts.igloo.aspects = members;
            aspects.o.nixos.marks = [ "o" ];
            aspects.m = {
              nixos.marks = [ "m" ];
              includes = [ "ed" ];
            };
            aspects.ed = {
              nixos.marks = [ "ed" ];
              fine.nixos.marks = [ "fine" ];
              includes = [ { nixos.marks = [ "inline" ]; } ];
            };
          }
          { aspects.ed = ed; }
        ]).config;
      modules = (genDelivery.project { selectNodes = v: v.hosts; } cnf values).nodes.igloo.classes.nixos;
      marks =
        (genMerge.evalModuleTree { } ([ { freeformType = t.lazyAttrsOf t.anything; } ] ++ modules))
        .config.marks;
      r = builtins.tryEval (builtins.deepSeq marks marks);
    in
    if r.success then r.value else "REFUSED";
  row = cnf: ed: {
    other = marksOf cnf ed [ "o" ];
    sibling = marksOf cnf ed [ "ed/fine" ];
    holder = marksOf cnf ed [ "ed" ];
    through = marksOf cnf ed [ "m" ];
    itself = marksOf cnf ed [ "ed/kid" ];
    below = marksOf cnf ed [ "ed/kid/low" ];
  };
  rows = cnf: {
    healthy = row cnf { kid.nixos.marks = [ "kid" ]; };
    condition = row cnf { kid = genMerge.mkIf (throw "condition") { }; };
    misspeltClass = row cnf { nixoss.port = 80; };
  };
  refused = {
    other = [ "o" ];
    sibling = [ "fine" ];
    holder = "REFUSED";
    through = "REFUSED";
    itself = "REFUSED";
    below = "REFUSED";
  };
  expected = {
    healthy = {
      other = [ "o" ];
      sibling = [ "fine" ];
      # The inline part of the holder is still delivered with it.
      holder = [
        "inline"
        "ed"
      ];
      through = [
        "inline"
        "ed"
        "m"
      ];
      itself = [ "kid" ];
      below = "REFUSED";
    };
    condition = refused;
    misspeltClass = refused;
  };
in
{
  flake.tests.sibling-of-a-throwing-key = {
    test-only-who-reaches-the-holder-is-refused = {
      expr = rows class;
      inherit expected;
    };
    test-the-same-under-a-provider-prefix = {
      expr = rows (class // { providerPrefix = [ "acme" ]; });
      inherit expected;
    };
  };
}
