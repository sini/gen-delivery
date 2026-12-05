# The path-carrying merge shapes (den-hoag-sqsru), shared by `tests/forward.nix` (values) and
# `tests-error-forward.nix` (refusals). Every shape's target is neither tree-shaped nor flat-placed, so
# its read takes `forward`'s path-context walk. Each shape is read at its target: the wrapper's
# imports, every module applied (`{ }`), as a list; a refusing shape throws when that list is forced.
#
# `cls` is the class of every cell and route: "c", or "root", the head a root key also carries, so the
# key decoder must tell the two apart by arity (an item key `["root", n, producer, name]` is not a root).
{ fx, lib }:
cls:
let
  inherit (fx) route own;
  at = node: {
    class = cls;
    inherit node;
  };
  ownCell = n: {
    ${cls} = [
      [
        "own"
        (own n)
      ]
    ];
  };
  w =
    name: o: from: path:
    route {
      inherit name path;
      order = [ o ];
      from = at from;
      select = "cell";
    };
  # A merge per level through distinct relay cells, l(i) -> x(i), y(i) -> l(i+1), at depth 4; the merge
  # routes a(i), b(i) carry the paths `pa`, `pb` and the orders `oa`, `ob`.
  ladder =
    pa: pb: oa: ob:
    let
      ix = lib.range 0 3;
      l = i: "l${toString i}";
    in
    {
      cells = lib.genAttrs (
        map l (lib.range 0 4)
        ++ lib.concatMap (i: [
          "x${toString i}"
          "y${toString i}"
        ]) ix
      ) ownCell;
      routes = lib.listToAttrs (
        lib.concatMap (
          i:
          let
            si = toString i;
          in
          [
            (lib.nameValuePair "x${si}" [ (w "x${si}" 0 (l i) [ ]) ])
            (lib.nameValuePair "y${si}" [ (w "y${si}" 0 (l i) [ ]) ])
            (lib.nameValuePair (l (i + 1)) [
              (w "a${si}" oa "x${si}" pa)
              (w "b${si}" ob "y${si}" pb)
            ])
          ]
        ) ix
      );
      read = "l4";
    };
  # t takes x (relaying s's occurrence `os`) at [ "sub" ], and s's `os` directly at `pb`.
  occWith = pb: {
    cells = {
      t = ownCell "t";
      x.${cls} = [
        [
          "ownx"
          (own "x")
        ]
      ];
      s.${cls} = [
        [
          "os"
          (own "s")
        ]
      ];
    };
    routes = {
      x = [ (w "xs" 0 "s" [ ]) ];
      t = [
        (w "a" 0 "x" [ "sub" ])
        (route {
          name = "b";
          order = [ 1 ];
          from = at "s";
          select = fx.occ "s" cls "os";
          path = pb;
        })
      ];
    };
    read = "t";
  };
  # s's `os` relayed s -> m -> x and m -> y at the root; t takes x at [ "sub" ] and y at `py`.
  relayWith = py: {
    cells = {
      s.${cls} = [
        [
          "os"
          (own "s")
        ]
      ];
      m.${cls} = [ ];
      x.${cls} = [ ];
      y.${cls} = [ ];
      t.${cls} = [ ];
    };
    routes = {
      m = [ (w "ms" 0 "s" [ ]) ];
      x = [ (w "xm" 0 "m" [ ]) ];
      y = [ (w "ym" 0 "m" [ ]) ];
      t = [
        (w "a" 0 "x" [ "sub" ])
        (w "b" 1 "y" py)
      ];
    };
    read = "t";
  };
  shapes = {
    ladderDP = ladder [ "sub" ] [ "sub" ] 0 1;
    # The y branch declared first at every merge.
    swap = ladder [ "sub" ] [ "sub" ] 1 0;
    # The x branch at [ "sub" ], the y branch at [ "other" ]: l0's `own` arrives at two paths.
    mixed = ladder [ "sub" ] [ "other" ] 0 1;
    # The flat merge walk's shape (every route at the root): the control that does not take the arm.
    ladderD = ladder [ ] [ ] 0 1;
    # A route from an empty cell beside a head: it carries nothing.
    vac = {
      cells = {
        t = ownCell "t";
        x.${cls} = [
          [
            "ownx"
            (own "x")
          ]
        ];
        e.${cls} = [ ];
      };
      routes = {
        x = [ (w "xe" 0 "e" [ ]) ];
        t = [
          (w "a" 0 "x" [ "sub" ])
          (w "b" 1 "e" [ "other" ])
        ];
      };
      read = "t";
    };
    occSame = occWith [ "sub" ];
    occDiff = occWith [ "other" ];
    # ladderDP plus a route from an empty cell whose placement aborts if a segment is read.
    lazy =
      let
        l = ladder [ "sub" ] [ "sub" ] 0 1;
      in
      l
      // {
        cells = l.cells // {
          z.${cls} = [ ];
        };
        routes = l.routes // {
          l4 = l.routes.l4 ++ [
            (w "z" 9 "z" [ (abort "P7: a segment of a route that carries nothing was forced") ])
          ];
        };
      };
    relayMix = relayWith [ "other" ];
    relaySame = relayWith [ "sub" ];
    # relaySame plus z (own `oz`) at [ "other" ] after it: two tags at the target's level, so their order is read.
    relayTwo =
      let
        r = relayWith [ "sub" ];
      in
      r
      // {
        cells = r.cells // {
          z.${cls} = [
            [
              "oz"
              (own "z")
            ]
          ];
        };
        routes = r.routes // {
          t = r.routes.t ++ [ (w "c" 2 "z" [ "other" ]) ];
        };
      };
  };
  applied =
    v:
    if builtins.isFunction v then
      applied (v { })
    else if builtins.isAttrs v then
      builtins.mapAttrs (_: applied) v
    else if builtins.isList v then
      map applied v
    else
      v;
  readOf =
    s:
    let
      r = fx.run {
        inherit (s) cells;
        routes.${cls} = s.routes;
        extraTerminals = lib.optionalAttrs (cls != "c") { ${cls} = fx.terminals.c; };
      };
      cs = r.projected.nodes.${s.read}.classes.${cls};
    in
    applied ((builtins.elemAt cs (builtins.length cs - 1)) { }).imports;
in
builtins.mapAttrs (_: readOf) shapes
