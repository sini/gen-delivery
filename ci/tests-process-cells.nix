# THE PER-PROCESS CELLS — one host's artifact read in a projection of n hosts
# (`one-host-fixture.nix`), with gen-scope's `resolve` spied: each call traces `label`, which
# `tests-process.nix` counts on stderr, and the evaluator's statistics count the thunks.
#
# Verdict is a PROCESS EXIT read by `tests-process.nix` (one fixture per process). Sources arrive as
# ARGUMENTS rather than through `fetchTree`, and every dependency is rebuilt from its own `lib/` with
# explicit arguments, so the spied `scope` reaches this library through its own formal: a flake's
# precomputed `.lib` output would already be bound to an unspied one. Only this library's `scope` is
# spied; gen-merge keeps the unspied instance, so the count is this library's resolutions alone.
{
  arm,
  libSrc,
  # `one-host-fixture.nix`, copied to the store beside this file rather than imported relative to it.
  fixtureSrc,
  # `binding-records-fixture.nix`, for the four `records-*` arms.
  recordsFixtureSrc ? null,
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
  # A trace label generated fresh per run by the runner, which counts its lines on stderr.
  label ? "",
  # The fixture size, as a string (`--argstr`).
  n ? "0",
  # `forward-fixture.nix` and nixpkgs, whose module system is its receiver (the `width` arm only).
  forwardFixtureSrc ? null,
  nixpkgsSrc ? null,
}:
let
  prelude = import "${genPreludeSrc}/lib";
  identity = import "${genIdentitySrc}/lib";
  graph = import "${genGraphSrc}/lib" { inherit prelude; };
  algebra = import "${genAlgebraSrc}/lib";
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
  genSchema = import "${genSchemaSrc}/lib" {
    inherit
      prelude
      algebra
      identity
      graph
      ;
    merge = genMerge;
  };
  aspects = import "${genAspectsSrc}/lib" {
    inherit prelude identity;
    algebra = import "${genAspectsAlgebraSrc}/lib";
    merge = genMerge;
    schema = genSchema;
  };
  # THE SPY: the same calculus, its `resolve` tracing `label` once per call, and gen-graph's
  # `expandPreorder` tracing `<label>-dfs` once per call.
  genDelivery = import libSrc {
    inherit
      aspects
      algebra
      prelude
      identity
      ;
    graph = graph // {
      expandPreorder = o: r: builtins.trace "${label}-dfs" (graph.expandPreorder o r);
    };
    scope = scope // {
      resolve =
        o: s: from:
        builtins.trace label (scope.resolve o s from);
    };
  };
  fixture = import fixtureSrc {
    inherit
      genDelivery
      aspects
      genMerge
      genSchema
      ;
  };
  at = members: atNamed members null;
  atNamed =
    members: named:
    fixture {
      n = builtins.fromJSON n;
      inherit members named;
    };

  # Same registry for projection and explicit validation. Only other/deep is dead.
  lintCnf.keySemantics.src.category = "class";
  lintValues =
    (genMerge.evalModuleTree { } [
      { options.aspects = (aspects.mkAspectSchema lintCnf).mkAspectOption { }; }
      {
        config.aspects.good.src = { };
        config.aspects.other.deep.description = "placeholder";
      }
    ]).config
    // {
      hosts.h.aspects = [ "good" ];
    };
  recordsCost =
    axis:
    (import recordsFixtureSrc {
      inherit genDelivery aspects genMerge;
      term = ((import "${genAspectsAlgebraSrc}/lib").term identity.hashIdentity).term;
    }).cost
      axis
      (builtins.fromJSON n);
  # n class functions beside n guards, each for its own option, all options in one submodule of gen-merge's (den-hoag-0f82s): the
  # guard's value outranks the function's. Its value is the sum of the options.
  oneSubmoduleAt =
    within:
    let
      lib = import "${nixpkgsSrc}/lib";
      put = v: if within then { u.v = v; } else { u = v; };
      k = builtins.fromJSON n;
      ix = builtins.genList (i: i) k;
      o = i: "o${toString i}";
      table = aspects.tableMount;
      cnf = {
        keySemantics.nixos.category = "class";
        nodeKinds.host = true;
        aspectModules = [
          {
            key = table;
            options.loom = genMerge.mkOption {
              type = genMerge.types.defineType {
                name = "table";
                mergeDefs = _: defs: { handed = builtins.concatMap (d: d.value.handed or [ ]) defs; };
              };
              default = { };
            };
          }
        ];
      };
      none = genMerge.mkForce [ ];
      host = aspects.pred.has "host";
      values =
        (genMerge.evalModuleTree { } [
          ((aspects.mkAspectSchema cnf).mkAspectModule { })
          {
            aspects.main = aspects.guard host {
              nixos = put (
                builtins.listToAttrs (
                  map (i: {
                    name = o i;
                    value = genMerge.mkForce i;
                  }) ix
                )
              );
            };
          }
          {
            aspects.main = {
              nixos.imports = map (i: { key = "slot:${o i}"; }) ix;
              includes = none;
              loom.handed = [
                {
                  includes = none;
                  nodes = map (
                    i:
                    aspects.guard host {
                      nixos = {
                        __lift = "slot:${o i}";
                        __functionArgs = { };
                        __functor = _: _: put { ${o i} = 1000; };
                      };
                    }
                    // {
                      slot = o i;
                      holds = {
                        class = "nixos";
                        slot = "slot:${o i}";
                        reads.host = false;
                      };
                    }
                  ) ix;
                }
              ];
            };
          }
        ]).config;
      src = "entity:${builtins.hashString "sha256" "box"}";
      content =
        (genDelivery.project {
          selectNodes = _: { box.aspects = [ "main" ]; };
          instances =
            aspects.instancesFor cnf values.aspects
              {
                suppliers.${src}.host = "box";
                containment = { };
              }
              {
                box = {
                  sources.host = src;
                  members = [ "main" ];
                };
              };
        } cnf values).nodes.box.classes.nixos;
      options =
        mkOption: type:
        builtins.listToAttrs (
          map (i: {
            name = o i;
            value = mkOption { inherit type; };
          }) ix
        );
      c =
        if within then
          (lib.evalModules {
            modules = [
              {
                options.u = lib.mkOption {
                  type = lib.types.submodule {
                    options.v = lib.mkOption {
                      type = lib.types.either lib.types.int (
                        lib.types.submodule { options = options lib.mkOption lib.types.int; }
                      );
                    };
                  };
                };
              }
            ]
            ++ content;
          }).config.u.v
        else
          (genMerge.evalModuleTree { } (
            [
              {
                options.u = genMerge.mkOption {
                  type = genMerge.types.submodule { options = options genMerge.mkOption genMerge.types.int; };
                };
              }
            ]
            ++ content
          )).config.u;
    in
    builtins.foldl' (a: i: a + c.${o i}) 0 ix;
  cells0 = {
    # One host, every user with an own value (`binding-records-fixture.nix` `cost`): more users, more parts that read the
    # value, more host parts between, and parts that do not read it beside those that do.
    records-users = recordsCost "users";
    records-parts = recordsCost "parts";
    records-depth = recordsCost "depth";
    records-mixed = recordsCost "mixed";
    # THE BYTE INSTRUMENT'S OWN FIXTURES (den-hoag-trbso §3a.2), library-free so the instrument's
    # properties do not move with the library. `instrumentPlant`: n forced list elements, each one
    # Value cell and one list slot. `instrumentSymbols`: n attributes, each interning one fresh
    # name, the letter s then the element's index; no identifier in this file may be that name, or
    # the cell's process has interned it before the fixture runs. Each value is n.
    instrumentPlant =
      let
        k = builtins.fromJSON n;
      in
      builtins.deepSeq (builtins.genList (i: i) k) k;
    instrumentSymbols =
      let
        k = builtins.fromJSON n;
      in
      builtins.deepSeq (builtins.listToAttrs (
        builtins.genList (i: {
          name = "s" + toString i;
          value = i;
        }) k
      )) k;
    project-with-dead =
      builtins.length
        (genDelivery.project { selectNodes = v: v.hosts; } lintCnf lintValues).nodes.h.classes.src;
    inspect-dead = (aspects.graphFacts lintCnf lintValues.aspects).deadNested;
    # One host's artifact, every host a member of `a`.
    one = (at 1).one;
    # Every host's declared members, the floor a content-decided key set reads; its value is the
    # host count.
    members = hostsIn (at 1).members;
    # The three-member arm: every host a member of `a`, `b` and `c`, where `c` includes `a`.
    one3 = (at 3).one;
    members3 = hostsIn (at 3).members;
    # The same, with one named value in an aspect no host includes, and with one every host reaches.
    one3Unrelated = (atNamed 3 "unrelated").one;
    members3Unrelated = hostsIn (atNamed 3 "unrelated").members;
    one3Reached = (atNamed 3 "reached").one;
    members3Reached = hostsIn (atNamed 3 "reached").members;
    # n hosts, each writing its own copy of one value that holds 5 named values of 5 named values each,
    # twice, plus a guard of its own (den-hoag-3i3et Part C, the reviewer's size3). Its value is the sum
    # of every host's delivered module count, each host's element ids forced.
    nestedCopies =
      let
        cnf.keySemantics.T.category = "class";
        hs = builtins.genList (i: "h${toString i}") (builtins.fromJSON n);
        leaf = i: {
          name = "leaf";
          T.num = [ i ];
        };
        mid = i: {
          name = "mid";
          includes = builtins.genList (j: leaf (i * 5 + j)) 5;
        };
        top = _: {
          name = "top";
          includes = builtins.genList mid 5;
        };
        values =
          (genMerge.evalModuleTree { } [
            ((aspects.mkAspectSchema cnf).mkAspectModule { })
            {
              options.hosts = genMerge.mkOption {
                type = genMerge.types.attrsOf genMerge.types.raw;
                default = { };
              };
            }
            {
              aspects = builtins.listToAttrs (
                map (h: {
                  name = h;
                  value.includes = [
                    (top 1)
                    (top 2)
                    (aspects.guard (aspects.pred.has "host") { T.marks = [ "g" ]; })
                  ];
                }) hs
              );
              hosts = builtins.listToAttrs (
                map (h: {
                  name = h;
                  value.aspects = [ h ];
                }) hs
              );
            }
          ]).config;
        src = h: "entity:${builtins.hashString "sha256" h}";
        p = genDelivery.project {
          selectNodes = _: values.hosts;
          instances =
            aspects.instancesFor cnf values.aspects
              {
                suppliers = builtins.listToAttrs (
                  map (h: {
                    name = src h;
                    value.host.name = h;
                  }) hs
                );
                containment = { };
              }
              (
                builtins.listToAttrs (
                  map (h: {
                    name = h;
                    value = {
                      members = [ h ];
                      sources.host = src h;
                    };
                  }) hs
                )
              );
        } cnf values;
      in
      builtins.foldl' (
        a: h: a + builtins.deepSeq p.nodes.${h}.elementIds.T (builtins.length p.nodes.${h}.classes.T)
      ) 0 hs;
    # The same with the submodule at an option of the target, and below an `either` inside a submodule of nixpkgs'.
    oneSubmodule = oneSubmoduleAt false;
    oneSubmoduleWithin = oneSubmoduleAt true;
    # A reader inside a submodule of another reader, n deep, as home-manager stands inside NixOS (den-hoag-0f82s). At
    # every level a class function beside a guard gives the value that stands there, and that one reads the level below.
    nestedReader =
      let
        lib = import "${nixpkgsSrc}/lib";
        table = aspects.tableMount;
        cnf = {
          keySemantics.nixos.category = "class";
          nodeKinds.host = true;
          aspectModules = [
            {
              key = table;
              options.loom = genMerge.mkOption {
                type = genMerge.types.defineType {
                  name = "table";
                  mergeDefs = _: defs: { handed = builtins.concatMap (d: d.value.handed or [ ]) defs; };
                };
                default = { };
              };
            }
          ];
        };
        none = genMerge.mkForce [ ];
        values =
          (genMerge.evalModuleTree { } [
            ((aspects.mkAspectSchema cnf).mkAspectModule { })
            { aspects.main = aspects.guard (aspects.pred.has "host") { nixos = { }; }; }
            {
              aspects.main = {
                nixos.key = "slot:h";
                includes = none;
                loom.handed = [
                  {
                    includes = none;
                    nodes = [
                      (
                        aspects.guard (aspects.pred.has "host") {
                          nixos = {
                            __lift = "slot:h";
                            __functionArgs = { };
                            __functor = _: _: { p = 1; };
                          };
                        }
                        // {
                          slot = "h";
                          holds = {
                            class = "nixos";
                            slot = "slot:h";
                            reads.host = false;
                          };
                        }
                      )
                    ];
                  }
                ];
              };
            }
          ]).config;
        src = "entity:${builtins.hashString "sha256" "box"}";
        content =
          (genDelivery.project {
            selectNodes = _: { box.aspects = [ "main" ]; };
            instances =
              aspects.instancesFor cnf values.aspects
                {
                  suppliers.${src}.host = "box";
                  containment = { };
                }
                {
                  box = {
                    sources.host = src;
                    members = [ "main" ];
                  };
                };
          } cnf values).nodes.box.classes.nixos;
        level =
          i:
          [
            {
              options.p = lib.mkOption {
                type = lib.types.int;
                default = 0;
              };
            }
          ]
          ++ content
          ++ (
            if i == 0 then
              [ { p = 1; } ]
            else
              [
                {
                  options.inner = lib.mkOption {
                    type = lib.types.submoduleWith { modules = level (i - 1); };
                    default = { };
                  };
                }
                ({ config, ... }: { p = config.inner.p; })
              ]
          );
      in
      (lib.evalModules { modules = level (builtins.fromJSON n); }).config.p;
    # n named values of one factory in ONE guard of one host (den-hoag-3i3et Part C): the guard's
    # instance holds n copies of `n`, each its own class. Its value is the count of delivered modules.
    callsOneGuard =
      let
        cnf.keySemantics.T.category = "class";
        values =
          (genMerge.evalModuleTree { } [
            ((aspects.mkAspectSchema cnf).mkAspectModule { })
            {
              options.hosts = genMerge.mkOption {
                type = genMerge.types.attrsOf genMerge.types.raw;
                default = { };
              };
            }
            {
              aspects.igloo = {
                T.marks = [ "igloo" ];
                includes = [
                  (aspects.guard (aspects.pred.has "host") {
                    T.marks = [ "g" ];
                    includes = builtins.genList (i: {
                      name = "n";
                      T.num = [ i ];
                    }) (builtins.fromJSON n);
                  })
                ];
              };
              hosts.igloo.aspects = [ "igloo" ];
            }
          ]).config;
        src = "entity:${builtins.hashString "sha256" "igloo"}";
        p = genDelivery.project {
          selectNodes = _: values.hosts;
          instances =
            aspects.instancesFor cnf values.aspects
              {
                suppliers.${src}.host.name = "igloo";
                containment = { };
              }
              {
                igloo = {
                  members = [ "igloo" ];
                  sources.host = src;
                };
              };
        } cnf values;
      in
      builtins.deepSeq p.nodes.igloo.elementIds.T (builtins.length p.nodes.igloo.classes.T);
    # Every host's artifact read; its value is the host count.
    every = hostsIn (at 1).every;
    # `forward`'s bucket width, n routes from n producers into ONE target, its
    # delivery and `check` forced; its value is the route count.
    width =
      let
        k = builtins.fromJSON n;
        fx = import forwardFixtureSrc {
          inherit genDelivery;
          lib = import "${nixpkgsSrc}/lib";
        };
        ix = builtins.genList (i: toString i) k;
        r = fx.run {
          cells = {
            t0.c = [
              [
                "own"
                (fx.own "t0")
              ]
            ];
          }
          // builtins.listToAttrs (
            map (i: {
              name = "p${i}";
              value.s = [
                [
                  "o${i}"
                  (fx.t "X${i}")
                ]
              ];
            }) ix
          );
          routes.c.t0 = map (
            i:
            fx.route {
              name = "g${i}";
              order = [ (builtins.fromJSON i) ];
              from = {
                class = "s";
                node = "p${i}";
              };
            }
          ) ix;
          extraTerminals.s = _: null;
        };
      in
      builtins.deepSeq [ r.realized.c.t0 r.check ] k;
    # `forward`'s relay depth, a W1 chain t0 -> ... -> tn at the root (`importsAt [ ]`), its
    # deepest target alone realized (`check` not forced); its value is the depth.
    depth =
      let
        d = builtins.fromJSON n;
        fx = import forwardFixtureSrc {
          inherit genDelivery;
          lib = import "${nixpkgsSrc}/lib";
        };
        tn = i: "t${toString i}";
        ix = builtins.genList (i: i) d;
        r = fx.run {
          cells = builtins.listToAttrs (
            map (i: {
              name = tn i;
              value.c = [
                [
                  "own"
                  (fx.own (tn i))
                ]
              ];
            }) (ix ++ [ d ])
          );
          routes.c = builtins.listToAttrs (
            map (i: {
              name = tn (i + 1);
              value = [
                (fx.route {
                  name = "h${toString i}";
                  order = [ 0 ];
                  from = {
                    class = "c";
                    node = tn i;
                  };
                  select = "cell";
                  path = [ ];
                })
              ];
            }) ix
          );
        };
      in
      builtins.deepSeq r.realized.c.${tn d} d;
    # `forward`'s merge depth, the twin ladder l0 .. ld, each l(i+1) with TWO W1 routes from
    # l(i) at the root (producers a and b), its deepest target alone realized; its value is the depth.
    ladder =
      let
        d = builtins.fromJSON n;
        fx = import forwardFixtureSrc {
          inherit genDelivery;
          lib = import "${nixpkgsSrc}/lib";
        };
        ln = i: "l${toString i}";
        ix = builtins.genList (i: i) d;
        hop =
          p: o: i:
          fx.route {
            name = "${p}${toString i}";
            producer = p;
            order = [ o ];
            from = {
              class = "c";
              node = ln i;
            };
            select = "cell";
            path = [ ];
          };
        r = fx.run {
          cells = builtins.listToAttrs (
            map (i: {
              name = ln i;
              value.c = [
                [
                  "own"
                  (fx.own (ln i))
                ]
              ];
            }) (ix ++ [ d ])
          );
          routes.c = builtins.listToAttrs (
            map (i: {
              name = ln (i + 1);
              value = [
                (hop "a" 0 i)
                (hop "b" 1 i)
              ];
            }) ix
          );
        };
      in
      builtins.deepSeq r.realized.c.${ln d} d;
    # A merge through DISTINCT relay cells per level, l(i) -> x(i), y(i) -> l(i+1), every
    # route W1 at the root, its deepest target alone realized; its value is the depth.
    mergeDepth =
      let
        d = builtins.fromJSON n;
        fx = import forwardFixtureSrc {
          inherit genDelivery;
          lib = import "${nixpkgsSrc}/lib";
        };
        ln = i: "l${toString i}";
        ix = builtins.genList (i: i) d;
        w1 =
          name: o: from:
          fx.route {
            inherit name;
            order = [ o ];
            from = {
              class = "c";
              node = from;
            };
            select = "cell";
            path = [ ];
          };
        own = t: {
          name = t;
          value.c = [
            [
              "own"
              (fx.own t)
            ]
          ];
        };
        r = fx.run {
          cells = builtins.listToAttrs (
            map (i: own (ln i)) (ix ++ [ d ])
            ++ builtins.concatMap (i: [
              (own "x${toString i}")
              (own "y${toString i}")
            ]) ix
          );
          routes.c = builtins.listToAttrs (
            builtins.concatMap (
              i:
              let
                si = toString i;
              in
              [
                {
                  name = "x${si}";
                  value = [ (w1 "x${si}" 0 (ln i)) ];
                }
                {
                  name = "y${si}";
                  value = [ (w1 "y${si}" 0 (ln i)) ];
                }
                {
                  name = ln (i + 1);
                  value = [
                    (w1 "a${si}" 0 "x${si}")
                    (w1 "b${si}" 1 "y${si}")
                  ];
                }
              ]
            ) ix
          );
        };
      in
      builtins.deepSeq r.realized.c.${ln d} d;
    # A merge through DISTINCT relay cells per level whose merge routes CARRY A PATH: mergeDepth's
    # shape with l(i+1)'s two routes at `importsAt [ "sub" ]`. The fixture's receiver declares no `sub`, so the read
    # is the deepest target's wrapper imports, every function-form module applied and forced (the carriage alone);
    # its value is the depth.
    mergePath =
      let
        d = builtins.fromJSON n;
        fx = import forwardFixtureSrc {
          inherit genDelivery;
          lib = import "${nixpkgsSrc}/lib";
        };
        ln = i: "l${toString i}";
        ix = builtins.genList (i: i) d;
        w1 =
          name: o: from: path:
          fx.route {
            inherit name path;
            order = [ o ];
            from = {
              class = "c";
              node = from;
            };
            select = "cell";
          };
        own = t: {
          name = t;
          value.c = [
            [
              "own"
              (fx.own t)
            ]
          ];
        };
        r = fx.run {
          cells = builtins.listToAttrs (
            map (i: own (ln i)) (ix ++ [ d ])
            ++ builtins.concatMap (i: [
              (own "x${toString i}")
              (own "y${toString i}")
            ]) ix
          );
          routes.c = builtins.listToAttrs (
            builtins.concatMap (
              i:
              let
                si = toString i;
              in
              [
                {
                  name = "x${si}";
                  value = [ (w1 "x${si}" 0 (ln i) [ ]) ];
                }
                {
                  name = "y${si}";
                  value = [ (w1 "y${si}" 0 (ln i) [ ]) ];
                }
                {
                  name = ln (i + 1);
                  value = [
                    (w1 "a${si}" 0 "x${si}" [ "sub" ])
                    (w1 "b${si}" 1 "y${si}" [ "sub" ])
                  ];
                }
              ]
            ) ix
          );
        };
        cs = r.projected.nodes.${ln d}.classes.c;
        applied =
          v:
          if builtins.isFunction v then
            applied (v { })
          else if builtins.isList v then
            map applied v
          else if builtins.isAttrs v then
            builtins.mapAttrs (_: applied) v
          else
            v;
      in
      builtins.deepSeq (applied (builtins.elemAt cs (builtins.length cs - 1) { }).imports) d;
    # The relay arms read at depth (`forward-relay-stack` and `forward-relay-flat` in
    # `tests-process.nix`), each over `forward-fixture.nix`, every W1 hop at the root unless named. A
    # succeeding arm's value is the depth; a refusing arm's read is unguarded, so its refusal text reaches
    # stderr.
    occRelay = relay.deep (
      relay.realizedOf {
        cells = relay.cellsN;
        routes.c = {
          t1 = [ (relay.w1 0 [ ] { }) ];
        }
        // relay.atHops 1 (i: [ (relay.occR i "own") ]);
      } (relay.tn relay.d)
    );
    shortcutDag = relay.deep (
      relay.realizedOf {
        cells = relay.cellsN // {
          tz = relay.own "tz";
        };
        routes.c = relay.chain [ ] // {
          tz = map (
            i:
            relay.fx.route {
              name = "z${toString i}";
              order = [ i ];
              from = {
                class = "c";
                node = relay.tn i;
              };
              select = "cell";
              path = [ ];
            }
          ) (builtins.genList (i: i) (relay.d + 1));
        };
      } "tz"
    );
    # the foot hop reads `captured`, so its probe refuses and every cell above falls back
    captureFoot = relay.deep (
      relay.force (
        (relay.wrapperOf (relay.run {
          cells = relay.cellsN;
          routes.c = relay.chain [ ] // {
            t1 = [
              (relay.w1 0 [
                {
                  captured = "node";
                  path = [ "name" ];
                }
              ] { })
            ];
          };
        }) (relay.tn relay.d))
          { }
      )
    );
    # an item-level placement fault at the foot
    refusingRelay = relay.deep (
      relay.realizedOf {
        cells = relay.cellsN;
        routes.c = relay.chain [ ] // {
          t1 = [ (relay.w1 0 [ { scope = "nope"; } ] { }) ];
        };
      } (relay.tn relay.d)
    );
    # an occurrence relay selecting a key t0 neither declares nor receives
    refusingKeyRelay = relay.deep (
      relay.realizedOf {
        cells = relay.cellsN;
        routes.c = relay.atHops 1 (i: [ (relay.occR i "nope") ]);
      } (relay.tn relay.d)
    );
    # a list-level fault at the foot: t1 holds h0 twice
    duplicateRelay = relay.deep (
      relay.realizedOf {
        cells = relay.cellsN;
        routes.c = relay.chain [ ] // {
          t1 = [
            (relay.w1 0 [ ] { })
            (relay.w1 0 [ ] { order = [ 1 ]; })
          ];
        };
      } (relay.tn relay.d)
    );
    # `check` and the diagnostics, the `refusing` walk over every target
    checkRelay =
      let
        r = relay.run {
          cells = relay.cellsN;
          routes.c = relay.chain [ ];
        };
      in
      relay.deep {
        inherit (r) check;
        inherit (r.diagnostics) cycles affected refusing;
      };
    # the controls: d-deep non-tail recursion (one frame per hop) and its foldl' twin (none)
    twinCtl =
      let
        f = i: if i == 0 then [ (relay.hop 0) ] else f (i - 1) ++ [ (relay.hop i) ];
      in
      relay.deep (f relay.d);
    twinFold = relay.deep (
      builtins.foldl' (acc: i: acc ++ [ (relay.hop i) ]) [ ] (builtins.genList (i: i) (relay.d + 1))
    );
  };
  relay = rec {
    d = builtins.fromJSON n;
    fx = import forwardFixtureSrc {
      inherit genDelivery;
      lib = import "${nixpkgsSrc}/lib";
    };
    tn = i: "t${toString i}";
    own = t: {
      c = [
        [
          "own"
          (fx.own t)
        ]
      ];
    };
    cellsN = builtins.listToAttrs (
      map (i: {
        name = tn i;
        value = own (tn i);
      }) (builtins.genList (i: i) (d + 1))
    );
    w1 =
      i: path: extra:
      fx.route (
        {
          name = "h${toString i}";
          order = [ 0 ];
          from = {
            class = "c";
            node = tn i;
          };
          select = "cell";
          inherit path;
        }
        // extra
      );
    occR =
      i: id:
      fx.route {
        name = "q${toString i}";
        order = [ 0 ];
        from = {
          class = "c";
          node = tn i;
        };
        select = fx.occ "t0" "c" id;
        path = [ ];
      };
    # t(i+1) <- routes i, for i from `lo` to d - 1
    atHops =
      lo: routes:
      builtins.listToAttrs (
        map (i: {
          name = tn (i + 1);
          value = routes i;
        }) (builtins.genList (i: i + lo) (d - lo))
      );
    chain = path: atHops 0 (i: [ (w1 i path { }) ]);
    run = s: fx.run ({ extraTerminals.s = _: null; } // s);
    realizedOf = s: t: (run s).realized.c.${t};
    wrapperOf =
      r: t:
      builtins.elemAt r.projected.nodes.${t}.classes.c (
        builtins.length r.projected.nodes.${t}.classes.c - 1
      );
    force =
      v:
      if builtins.isFunction v then
        force (v { })
      else if builtins.isList v then
        map force v
      else if builtins.isAttrs v then
        builtins.mapAttrs (_: force) v
      else
        v;
    hop = i: {
      k = i;
      v = "own-${toString i}";
    };
    deep = v: builtins.deepSeq v d;
  };
  hostsIn = m: builtins.deepSeq m (builtins.length (builtins.attrNames m));
  # THE ORDER COST CELLS (den-hoag-zln6g §3a): node `h` reads a chain `r -> c0 -> ... -> c<n-1>` or a
  # shared diamond (`r` includes `x0 .. x<n-1>`, each including `s`), every aspect contributing class
  # `T`; node `p`, a poisoned second receiver, names a member that does not exist, so any read of it
  # refuses. Each value is the count of items `h` reaches.
  orderCells =
    let
      k = builtins.fromJSON n;
      cnf.keySemantics.T.category = "class";
      ix = builtins.genList (i: i) k;
      c = i: "c${toString i}";
      x = i: "x${toString i}";
      shapes = {
        chain = {
          r = {
            T.marks = [ "r" ];
            includes = [ (c 0) ];
          };
        }
        // builtins.listToAttrs (
          map (i: {
            name = c i;
            value = {
              T.marks = [ (c i) ];
              includes = if i + 1 < k then [ (c (i + 1)) ] else [ ];
            };
          }) ix
        );
        diamond = {
          r = {
            T.marks = [ "r" ];
            includes = map x ix;
          };
          s.T.marks = [ "s" ];
        }
        // builtins.listToAttrs (
          map (i: {
            name = x i;
            value = {
              T.marks = [ (x i) ];
              includes = [ "s" ];
            };
          }) ix
        );
      };
      valuesOf =
        shape:
        (genMerge.evalModuleTree { } [
          ((aspects.mkAspectSchema cnf).mkAspectModule { })
          {
            options.hosts = genMerge.mkOption {
              type = genMerge.types.attrsOf genMerge.types.raw;
              default = { };
            };
          }
          {
            aspects = shapes.${shape};
            hosts.h.aspects = [ "r" ];
            hosts.p.aspects = [ "nope" ];
          }
        ]).config;
      projectAt =
        shape: opts: genDelivery.project ({ selectNodes = v: v.hosts; } // opts) cnf (valuesOf shape);
      disciplines = {
        default = { };
        shortlex.order = "shortlex";
        preorder.order = "preorder";
      };
      reads = {
        # The projection spine and the class list's length (the realization predicate's read).
        spine =
          p: builtins.deepSeq (builtins.attrNames p.nodes.h.classes) (builtins.length p.nodes.h.classes.T);
        # The forced aligned lists: every payload and element id, in order.
        forced =
          p:
          builtins.deepSeq [
            p.nodes.h.classes.T
            p.nodes.h.elementIds.T
          ] (builtins.length p.nodes.h.elementIds.T);
      };
      listsOf =
        g:
        builtins.deepSeq [
          g.roots
          (builtins.mapAttrs (_: it: it.successors) g.items)
        ] g;
    in
    builtins.listToAttrs (
      builtins.concatMap (
        shape:
        builtins.concatMap (
          read:
          map (d: {
            name = "order-${shape}-${read}-${d}";
            value = reads.${read} (projectAt shape disciplines.${d});
          }) (builtins.attrNames disciplines)
        ) (builtins.attrNames reads)
        ++ [
          # The relation's lists alone, forced, and the same lists walked once by gen-graph's
          # (unspied) `expandPreorder`: the allowance is the difference.
          {
            name = "order-${shape}-lists";
            value = builtins.length (
              builtins.attrNames (listsOf (projectAt shape { }).occurrenceGraph.h).items
            );
          }
          {
            name = "order-${shape}-dfs";
            value =
              let
                g = listsOf (projectAt shape { }).occurrenceGraph.h;
                w =
                  (graph.expandPreorder { } {
                    inherit (g) roots;
                    key = k: k;
                    edges = k: g.items.${k}.successors;
                  }).nodes;
              in
              builtins.deepSeq w (builtins.length w);
          }
        ]
      ) (builtins.attrNames shapes)
    );
  cells = cells0 // orderCells;
in
builtins.deepSeq cells.${arm} cells.${arm}
