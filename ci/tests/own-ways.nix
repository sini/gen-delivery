# A FUNCTION IN A PLAIN ASPECT'S LIST, REACHED THROUGH AN INSTANCE. gen-aspects decides it for a node where a way
# of the node's own leads to it; what is delivered, and what a question about the node says, follow that decision,
# a refusal with its reason included. The programs and what each node must have are gen-aspects' own
# (`own-ways.nix` of its fixtures), read here through `membershipGraph`, `project` and `realize` with a module
# evaluation, in both list orders (`../cuts-fixture.nix`).
{
  aspects,
  doorOver,
  genDelivery,
  genMerge,
  ownWays,
  ...
}:
let
  F = import ../cuts-fixture.nix {
    inherit
      aspects
      doorOver
      genDelivery
      genMerge
      ;
  };
  inherit (F) has rev src;
  programs = ownWays {
    inherit (F) inc cut m;
    undecided = aspects.guard (aspects.pred.has "someone");
    off = aspects.guard (aspects.pred.not (aspects.pred.has "host"));
    on = aspects.guard (aspects.pred.has "host");
    inList = a: "${a}/includes/[\"a:1\",\"aspects\",\"${a}\",\"includes\",0]";
  };
  read =
    keyed: p:
    let
      lowered = programs.lower doorOver p;
      build =
        cuts:
        F.run {
          inherit keyed cuts;
          inherit (p) fns;
          placed = lowered.closures;
          defs = [ lowered.tree ];
          scopes = builtins.mapAttrs (n: s: s // (if n == "h" then { } else { host = "h"; })) p.scopes;
        };
      at =
        aspect: user:
        let
          row = (build { }).instances.byNode.h;
          inList = "${aspect}/includes/";
        in
        builtins.filter (
          i:
          let
            of = builtins.head row.instantiates.${i};
          in
          (of == aspect || builtins.substring 0 (builtins.stringLength inList) of == inList)
          && (row.vertices.${i}.formals.user or null) == (if user == null then null else src user)
        ) (builtins.attrNames row.instantiates);
      r = build ((p.cuts or (_: { })) at);
    in
    builtins.mapAttrs (n: _: built r n) p.scopes;
  # Where a node is refused, what is built refuses, and the question about it stays open. `realize` builds all
  # nodes at once, so its answer for a node beside a refused one is the refusal.
  wanted =
    p:
    let
      isRefused = w: builtins.substring 0 7 w == "REFUSED";
      any = builtins.any isRefused (builtins.attrValues p.want);
    in
    builtins.mapAttrs (
      _: w:
      if isRefused w then
        "refused and open"
      else if any then
        "${w}, beside a refused one"
      else
        w
    ) p.want;
  built =
    r: n:
    let
      got = has r n;
      g = r.projected.membershipGraph.${n};
      isOpen = g.undecided.items != { } || g.undecided.roots.aspects != [ ];
    in
    if !(builtins.isAttrs got) then
      if isOpen then "${got}, and open" else got
    else if got.projected == "REFUSED" && got.realized == "REFUSED" && isOpen then
      "refused and open"
    else if got.asked == got.projected && got.realized == "REFUSED" && !isOpen then
      "${got.asked}, beside a refused one"
    else
      got;
  inBothOrders =
    f:
    builtins.mapAttrs (
      _: p: [
        (f (p (xs: xs)))
        (f (p rev))
      ]
    );
  cells = keyed: rows: {
    expr = inBothOrders (read keyed) rows;
    expected = inBothOrders wanted rows;
  };
in
{
  flake.tests.own-ways = {
    test-each-way-without-a-cut-key = cells false programs.ways;
    test-each-way-with-a-cut-key-nobody-uses = cells true programs.ways;
    test-unlike-cuts-where-the-own-way-is-a-plain-aspect = cells true programs.plain;
    test-unlike-cuts-where-the-own-way-is-a-function = cells true programs.function;
    test-unlike-cuts-handed-at-places = cells true programs.places;
    test-what-else-a-way-decides = cells true programs.others;
  };
}
