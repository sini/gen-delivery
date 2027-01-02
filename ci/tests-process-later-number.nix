# PROCESS CELLS in a file of their own, since an attribute added to `tests-process-cells.nix` is a thunk of
# every cell in it. The number of a copy that waits for a comparison that fails: a failure nothing catches leaves
# its trace on stderr, where `tests-process.nix` reads the text beside it. And the cost of `n` derivations of one
# output path, each inside the last, below a cut. And what hosts with one member set share.
# And what one more aspect costs a host.
{
  arm,
  n,
  libSrc,
  genPreludeSrc,
  genIdentitySrc,
  genGraphSrc,
  genAlgebraSrc,
  genScopeSrc,
  genTypesSrc,
  genMemoSrc,
  genMergeSrc,
  genSchemaSrc,
  genAspectsSrc,
  genAspectsAlgebraSrc,
  ...
}:
let
  prelude = import "${genPreludeSrc}/lib";
  identity = import "${genIdentitySrc}/lib";
  algebra = import "${genAlgebraSrc}/lib";
  graph = import "${genGraphSrc}/lib" { inherit prelude; };
  scope = import "${genScopeSrc}/lib" {
    inherit
      algebra
      graph
      identity
      prelude
      ;
  };
  genMerge = import "${genMergeSrc}/lib" {
    inherit prelude scope;
    types = import "${genTypesSrc}/lib" { inherit algebra identity prelude; };
    memo = import "${genMemoSrc}/lib" { inherit graph prelude; };
  };
  aspectsAlgebra = import "${genAspectsAlgebraSrc}/lib";
  aspects = import "${genAspectsSrc}/lib" {
    inherit prelude identity;
    algebra = aspectsAlgebra;
    merge = genMerge;
    schema = import "${genSchemaSrc}/lib" {
      inherit
        algebra
        graph
        identity
        prelude
        ;
      merge = genMerge;
    };
  };
  deps = {
    inherit aspects genMerge;
    genDelivery = import libSrc {
      inherit
        algebra
        aspects
        graph
        identity
        prelude
        scope
        ;
    };
    doorOver = import "${genAspectsSrc}/ci/fixtures/closure-door.nix" {
      inherit aspects;
      T = aspectsAlgebra.term identity.hashIdentity;
    };
  };
  fixture = import ./asked-alone-fixture.nix deps;
  cuts = import ./cuts-fixture.nix deps;
  memberOrders =
    rotated:
    let
      size = builtins.fromJSON n;
      turned =
        i: builtins.genList (j: "a${toString (if i + j < size then i + j else i + j - size)}") size;
      r = cuts.run {
        scopes = builtins.listToAttrs (
          builtins.genList (i: {
            name = "h${toString i}";
            value = turned (if rotated then i else 0);
          }) 16
        );
        defs = [
          (builtins.listToAttrs (
            map (name: {
              inherit name;
              value = cuts.m name;
            }) (turned 0)
          ))
        ];
      };
      inherit (r.projectWith { }) nodes;
    in
    builtins.foldl' (s: h: s + builtins.length nodes.${h}.classes.T) 0 (builtins.attrNames nodes);
  # `n` more aspects: each a member that includes one and the same, or a chain of them below one member.
  grow = growWhere { };
  growCut = growWhere { cuts.h = [ "spare" ]; } "flat" true true;
  growWhere =
    extra: shape: byValue: withInstances:
    let
      size = builtins.fromJSON n;
      nameOf = i: "a${toString (1000 + i)}";
      names = builtins.genList nameOf size;
      a = r.values.aspects;
      to = name: if byValue then a.${name} else name;
      r = cuts.run (
        extra
        // {
          keyed = false;
          scopes.h = if shape == "flat" then names else [ (nameOf 0) ];
          defs = [
            (
              builtins.listToAttrs (
                builtins.genList (i: {
                  name = nameOf i;
                  value =
                    cuts.m (nameOf i)
                    // cuts.inc (
                      if shape == "flat" then
                        [ (to "base") ]
                      else if i + 1 < size then
                        [ (to (nameOf (i + 1))) ]
                      else
                        [ ]
                    );
                }) size
              )
              // {
                base = cuts.m "base";
                ${if extra ? cuts then "spare" else null} = cuts.m "spare";
              }
            )
          ];
        }
      );
    in
    builtins.length
      (r.projectWith (if withInstances then { inherit (r) instances; } else { })).nodes.h.classes.T;
  # `n` hosts that each have a list of sixteen, by name or by value, where one of them cuts one of those. `fired`: each
  # host has a function of its own that leads to the list, as each user of a host has.
  cutIncludes = cutIncludesIn false;
  # `own`: that function lists them itself
  cutIncludesIn =
    own: fired: by:
    let
      names = builtins.genList (j: "a${toString j}") 16;
      hosts = [ "h" ] ++ builtins.genList (i: "h${toString i}") (builtins.fromJSON n - 1);
      r = cuts.run {
        keyed = false;
        cuts.h = [ "a1" ];
        ${if fired then "placed" else null}.fire =
          { host, ... }:
          cuts.inc (if own then map (by r.values.aspects) names else [ (by r.values.aspects "list") ]);
        scopes = builtins.listToAttrs (
          map (name: {
            inherit name;
            value = [ "box" ];
          }) hosts
        );
        defs = [
          (
            builtins.listToAttrs (
              map (name: {
                inherit name;
                value = cuts.m name;
              }) names
            )
            // {
              ${if fired then "list" else null} = cuts.inc (map (by r.values.aspects) names);
              box = cuts.inc (if fired then [ r.door.nodes.fire ] else map (by r.values.aspects) names);
            }
          )
        ];
      };
      inherit (r.projected) nodes;
    in
    builtins.foldl' (s: h: s + builtins.length nodes.${h}.classes.T) 0 hosts;
in
{
  grow-flat-name-plain = grow "flat" false false;
  grow-flat-value-plain = grow "flat" true false;
  grow-flat-name-instances = grow "flat" false true;
  grow-flat-value-instances = grow "flat" true true;
  grow-flat-value-cut = growCut;
  grow-chain-name-plain = grow "chain" false false;
  grow-chain-value-plain = grow "chain" true false;
  grow-chain-name-instances = grow "chain" false true;
  grow-chain-value-instances = grow "chain" true true;
  later-number = builtins.stringLength fixture.lastNumber;
  # the same number where the two values have names of their own
  later-number-two-names =
    (fixture.answers "laterTwoNames" (fixture.program "laterTwoNames" "unreadable")).own.q;
  # the innermost holds what is cut, and the host has the first alone
  nested-repeat =
    let
      derivation = includes: {
        name = "d";
        type = "derivation";
        outPath = "/d";
        T.marks = [ "d" ];
        inherit includes;
      };
      r = cuts.run {
        scopes.h = [ "a" ];
        defs = [
          {
            a = {
              without = [ "x" ];
              includes = builtins.foldl' (inner: _: [ (derivation inner) ]) [ "x" ] (
                builtins.genList (i: i) (builtins.fromJSON n)
              );
            };
            x = cuts.m "x";
          }
        ];
      };
    in
    builtins.length r.projected.nodes.h.classes.T;
  cut-includes-name = cutIncludes false (_: name: name);
  cut-includes-value = cutIncludes false (a: name: a.${name});
  cut-own-name = cutIncludesIn true true (_: name: name);
  cut-fired-name = cutIncludes true (_: name: name);
  cut-fired-value = cutIncludes true (a: name: a.${name});
  # sixteen hosts with the same `n` members, all in one order, or each starting at a member of its own
  member-orders = memberOrders false;
  member-orders-rotated = memberOrders true;
}
.${arm}
