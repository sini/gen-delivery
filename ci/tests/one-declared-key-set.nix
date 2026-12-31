# ONE DECLARED KEY SET (den-hoag-7z9yc arm 1). A node's `classes`, `elementIds` and
# `occurrenceIds.<n>` share one key set, the declared delivery classes, `[ ]` where a class has no
# content there, so reading one class decides no other. Each cell names the defect that turns it red.
#
# The throwing class condition stands in for any condition a read must not ask (`mkIf user.wantsHome`
# where no user has the field): reading nixos must answer, and reading home is the control that it
# does throw. Contents are compared, never their order.
{
  genDelivery,
  aspects,
  genMerge,
  nixpkgs,
  ...
}:
let
  inherit (nixpkgs) lib;
  inherit (lib) mkIf mkOption;
  inherit (aspects) guard pred;
  marksOf =
    modules:
    builtins.concatStringsSep " " (
      builtins.sort builtins.lessThan
        (lib.evalModules {
          modules = [
            {
              options.marks = mkOption {
                type = lib.types.listOf lib.types.str;
                default = [ ];
              };
            }
          ]
          ++ modules;
        }).config.marks
    );
  term = { modules, ... }: marksOf modules;
  safe =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "REFUSED";
  mark = n: { marks = [ n ]; };
  # The class condition no read of another class may ask.
  asked = mkIf (throw "gen-delivery test: home's condition was asked") (mark "~home");
  cnfOf = classes: {
    nodeKinds = [
      "host"
      "user"
    ];
    keySemantics = lib.genAttrs classes (_: {
      category = "class";
    });
    moduleArgs = {
      lib = true;
      config = true;
      options = true;
    };
  };
  valuesOf =
    cnf: files:
    (genMerge.evalModuleTree { } ([ ((aspects.mkAspectSchema cnf).mkAspectModule { }) ] ++ files))
    .config;
  defs =
    name:
    map (value: {
      aspects.${name} = value;
    });

  # ── THE STATIC PATH: no instance relation, every node's reach shared per member set ──
  # `h0` and `h1` list `x` alone (one member: `staticAt`), `hm` lists `x` and `s` (`staticBySet`).
  staticOf =
    {
      classes ? [
        "home"
        "nixos"
      ],
      files,
      nodes ? {
        h0 = [ "x" ];
        h1 = [ "x" ];
        hm = [
          "x"
          "s"
        ];
      },
      deliveryClasses ? { },
    }:
    let
      cnf = cnfOf classes;
    in
    genDelivery.project {
      selectNodes = _: builtins.mapAttrs (_: as: { aspects = as; }) nodes;
      inherit deliveryClasses;
    } cnf (valuesOf cnf files);
  realized = terminals: p: genDelivery.realize { } terminals p;
  both = {
    nixos = term;
    home = term;
  };
  z04 = staticOf {
    files =
      defs "x" [
        {
          nixos = mark "x";
          home = asked;
        }
      ]
      ++ defs "s" [ { nixos = mark "s"; } ];
  };

  # ── THE PER-NODE STRATA: an instance relation, `h0` with no user and `h1` with `ann` ──
  src = kind: n: "${kind}:${builtins.hashString "sha256" "${kind}/${n}"}";
  hostOf.ann = "h1";
  hosts = [
    "h0"
    "h1"
  ];
  users = builtins.attrNames hostOf;
  isHost = n: builtins.elem n hosts;
  withUsers =
    files:
    let
      cnf = cnfOf [
        "home"
        "nixos"
      ];
      values = valuesOf cnf files;
      entity = parent: key: identity: {
        inherit parent key identity;
        marked = false;
        bindings = { };
      };
      nodes = hosts ++ users;
      instances =
        aspects.instancesFor cnf values.aspects
          {
            suppliers =
              lib.listToAttrs (map (h: lib.nameValuePair (src "host" h) { host = h; }) hosts)
              // lib.listToAttrs (map (u: lib.nameValuePair (src "user" u) { user = u; }) users);
            containment =
              lib.genAttrs hosts (h: entity null "host" (src "host" h))
              // builtins.mapAttrs (u: h: entity h "user" (src "user" u)) hostOf;
            cuts = { };
          }
          (
            lib.genAttrs nodes (n: {
              members = [ "x" ];
              sources =
                if isHost n then
                  { host = src "host" n; }
                else
                  {
                    host = src "host" hostOf.${n};
                    user = src "user" n;
                  };
            })
          );
    in
    genDelivery.project {
      selectNodes =
        _:
        lib.genAttrs nodes (_: {
          aspects = [ "x" ];
        });
      inherit instances;
    } cnf values;
  forUser = body: guard (pred.has "user") body;
  # Content beside a function of the user (shape "two"), and in one (shape "once").
  two = withUsers (
    defs "x" [
      { nixos = mark "p"; }
      (forUser { home = asked; })
    ]
  );
  once = withUsers (
    defs "x" [
      (forUser {
        nixos = mark "k";
        home = asked;
      })
    ]
  );
  oneClassRead = p: n: {
    realize = safe (realized both p).nixos.${n};
    elementIds = safe (builtins.length p.nodes.${n}.elementIds.nixos);
    occurrenceIds = safe (builtins.length p.occurrenceIds.${n}.nixos);
    home = safe ((realized both p).home.${n} or "ABSENT");
  };

  # ── A CONSUMER'S `//` REWRITE IS READ EXACTLY ──
  rewriteOf =
    how:
    let
      p = staticOf {
        files = defs "x" [ { nixos = mark "p"; } ];
        nodes.h0 = [ "x" ];
      };
      nd = p.nodes.h0;
      edits = {
        add = nd // {
          classes = nd.classes // {
            nixos = nd.classes.nixos ++ [ (mark "added") ];
          };
        };
        replace = nd // {
          classes = nd.classes // {
            nixos = [ (mark "replaced") ];
          };
        };
        remove = nd // {
          classes = removeAttrs nd.classes [ "nixos" ];
        };
        newClass = nd // {
          classes = nd.classes // {
            extra = [ (mark "e") ];
          };
        };
      };
      r = builtins.tryEval (
        builtins.deepSeq (realized both (p // { nodes.h0 = edits.${how}; })).nixos
          (realized both (p // { nodes.h0 = edits.${how}; })).nixos
      );
    in
    if r.success then r.value.h0 or "ABSENT" else "REFUSED";

  # ── A ROUTE FROM A DECLARED, EMPTY CLASS ──
  route = fc: {
    name = "probe";
    producer = "h0";
    order = [ 0 ];
    site = "probe:fwd";
    required = true;
    from = {
      class = fc;
      node = "h0";
      select = "declared";
    };
    recipe.importsAt = [ ];
  };
  onlyNixos = staticOf {
    files = defs "x" [ { nixos = mark "a"; } ];
    nodes.h0 = [ "x" ];
  };
  forwarded =
    tc: fc: (genDelivery.forward { routes.${tc}.h0 = [ (route fc) ]; } both onlyNixos).projected;

  # ── THE THREE KEY SETS AND THEIR LENGTHS ──
  keysAndLengths = p: n: {
    classes = builtins.mapAttrs (_: builtins.length) p.nodes.${n}.classes;
    elementIds = builtins.mapAttrs (_: builtins.length) p.nodes.${n}.elementIds;
    occurrenceIds = builtins.mapAttrs (_: builtins.length) p.occurrenceIds.${n};
  };
  homeEmpty = {
    home = 0;
    nixos = 1;
  };

  # ── THE DECLARED KEY-SET LAW, BESIDE THE CATEGORY EXCLUSIONS ──
  # realization-predicate's hand-built registry, one key of each category that can carry a module:
  # `nixos` (a class with content), `metrics` (a class given the fabricated empty module), `chan` (a
  # channel), `facetKey` (a facet) and `nested` (declared nowhere). Every one carries the same shape.
  lawProjection =
    let
      withImports = {
        imports = [ ({ ... }: { }) ];
      };
    in
    genDelivery.project { selectNodes = v: v.hosts; }
      {
        keySemantics = {
          nixos.category = "class";
          metrics.category = "class";
          chan.category = "channel";
          facetKey.category = "facet";
        };
      }
      {
        aspects.web = {
          name = "web";
          nixos = withImports;
          metrics = {
            imports = [ ];
          };
          chan = withImports;
          facetKey = withImports;
          nested = withImports;
        };
        hosts.n1 = {
          name = "n1";
          aspects = [ "web" ];
        };
      };
  declaredOnly = {
    metrics = 0;
    nixos = 1;
  };

  # ── FORWARDING ONE OF TWO MODULES ──
  # `h0` lists `a` and `b`, each with nixos content; a route from nixos@h0 into home@h0 selects
  # b's occurrence, named by its element id (a field the occurrence ids are checked against).
  twoMods = staticOf {
    files = defs "a" [ { nixos = mark "A"; } ] ++ defs "b" [ { nixos = mark "B"; } ];
    nodes.h0 = [
      "a"
      "b"
    ];
  };
  pickB =
    let
      bId = builtins.elemAt twoMods.nodes.h0.elementIds.nixos 1;
      f = genDelivery.forward {
        routes.home.h0 = [
          (
            route "nixos"
            // {
              from = {
                class = "nixos";
                node = "h0";
                select.occurrence = {
                  node = "h0";
                  class = "nixos";
                  id = bId;
                };
              };
            }
          )
        ];
      } both twoMods;
    in
    {
      home = safe (realized both f.projected).home.h0;
      nixos = safe (realized both f.projected).nixos.h0;
      ids = safe f.projected.occurrenceIds.h0.home;
      bIsTheSecond = bId == builtins.elemAt twoMods.occurrenceIds.h0.nixos 1;
    };

  # ── THE COLLISION'S DEMAND SCOPE ──
  # Authored A and B, both with content, land in delivery class Y; X is its own.
  collision = staticOf {
    classes = [
      "A"
      "B"
      "X"
    ];
    files = defs "x" [
      {
        A = mark "a";
        B = mark "b";
        X = mark "x";
      }
    ];
    nodes.h0 = [ "x" ];
    deliveryClasses.h0 = {
      A = "Y";
      B = "Y";
    };
  };
  collided = realized {
    X = term;
    Y = term;
  } collision;
in
{
  flake.tests.one-declared-key-set = {
    # ── 13a (z04) and 1a's static arm: a nixos read does not refuse because home's condition throws ──
    # RED (every key's content decided, main's `classesOf` in `orderOf`, or the content-keyed
    # spine): every nixos read is REFUSED. The home read is the control that the condition throws.
    test-a-nixos-read-asks-no-home-condition-on-the-static-path = {
      expr = {
        one = oneClassRead z04 "h0";
        set = safe (realized both z04).nixos.hm;
      };
      expected = {
        one = {
          realize = "x";
          elementIds = 1;
          occurrenceIds = 1;
          home = "REFUSED";
        };
        set = "s x";
      };
    };
    # ── 1a: shapes `two` and `once`, at a host with a user and one without ──
    # RED (the node-wide collision check over every class, or `classes` keyed by content): the id
    # and realize reads at h1 are REFUSED.
    test-a-nixos-read-asks-no-home-condition-at-a-user-host = {
      expr = {
        two = {
          h0 = oneClassRead two "h0";
          h1 = oneClassRead two "h1";
        };
        once = oneClassRead once "h1";
      };
      expected = {
        two = {
          h0 = {
            realize = "p";
            elementIds = 1;
            occurrenceIds = 1;
            # `realize`'s home spine asks every node's home, h1's included: the control fires here too.
            home = "REFUSED";
          };
          h1 = {
            realize = "p";
            elementIds = 1;
            occurrenceIds = 1;
            home = "REFUSED";
          };
        };
        once = {
          realize = "k";
          elementIds = 1;
          occurrenceIds = 1;
          home = "REFUSED";
        };
      };
    };
    # ── 2: a consumer's exact `//` rewrite, through `realize` ──
    # RED (a second, derived field that `realize` reads): the rewrite is ignored, `p` four times.
    test-a-rewrite-of-classes-is-what-realize-reads = {
      expr = lib.genAttrs [ "add" "replace" "remove" "newClass" ] rewriteOf;
      expected = {
        add = "added p";
        replace = "replaced";
        remove = "ABSENT";
        newClass = "REFUSED";
      };
    };
    # ── 3: a route from a declared class with no content at its node ──
    # RED (`elementIds`/`occurrenceIds` keyed by content): `forward` refuses that the projection
    # carries no `occurrenceIds.h0.home`. The populated-source route is the control.
    test-a-route-from-a-declared-empty-class-is-accepted = {
      expr = {
        empty = safe (genDelivery.realize { } both (forwarded "nixos" "home")).nixos.h0;
        control = safe (genDelivery.realize { } both (forwarded "home" "nixos")).home.h0;
      };
      expected = {
        empty = "a";
        control = "a";
      };
    };
    # ── 4: the three key sets agree, with a declared, empty class, on both strata ──
    # RED (ids keyed by content): `elementIds` and `occurrenceIds` lack `home`.
    test-the-three-key-sets-are-the-declared-classes = {
      expr = {
        static = keysAndLengths onlyNixos "h0";
        strata = keysAndLengths (withUsers (defs "x" [ { nixos = mark "a"; } ])) "h1";
      };
      expected = {
        static = {
          classes = homeEmpty;
          elementIds = homeEmpty;
          occurrenceIds = homeEmpty;
        };
        strata = {
          classes = homeEmpty;
          elementIds = homeEmpty;
          occurrenceIds = homeEmpty;
        };
      };
    };
    # ── 5: the key set of all three fields is the declared classes, and only they ──
    # Key presence denotes declaration, not content: `metrics` is a key with an empty list, while the
    # channel, the facet and the undeclared key are no key at all, though each carries a module.
    # RED (any of the three keyed by content, main's `classes`): `[ "nixos" ]`.
    test-the-key-set-law-holds-beside-the-category-exclusions = {
      expr = {
        classes = builtins.attrNames lawProjection.nodes.n1.classes;
        elementIds = builtins.attrNames lawProjection.nodes.n1.elementIds;
        occurrenceIds = builtins.attrNames lawProjection.occurrenceIds.n1;
        lengths = keysAndLengths lawProjection "n1";
      };
      expected = {
        classes = [
          "metrics"
          "nixos"
        ];
        elementIds = [
          "metrics"
          "nixos"
        ];
        occurrenceIds = [
          "metrics"
          "nixos"
        ];
        lengths = {
          classes = declaredOnly;
          elementIds = declaredOnly;
          occurrenceIds = declaredOnly;
        };
      };
    };
    # ── 11: forwarding one of two modules by its occurrence ──
    # RED (the occurrence ids permuted at the same length, which `forward`'s checks accept): `A`.
    test-forwarding-one-of-two-modules-takes-that-module = {
      expr = pickB;
      expected = {
        home = "B";
        nixos = "A B";
        # A relayed module is no occurrence of the class it is relayed into.
        ids = [ null ];
        bIsTheSecond = true;
      };
    };
    # ── 14: a delivery collision refuses where its class is read ──
    # RED (the node-wide collision check restored): `x` and the key read are REFUSED. The refusal
    # text is held on the error plane; `y` here is the control that it fires.
    test-a-collision-refuses-only-where-its-class-is-read = {
      expr = {
        x = safe collided.X.h0;
        keys = safe (builtins.attrNames collided);
        classKeys = safe (builtins.attrNames collision.nodes.h0.classes);
        y = safe collided.Y.h0;
      };
      expected = {
        x = "x";
        keys = [
          "X"
          "Y"
        ];
        classKeys = [
          "X"
          "Y"
        ];
        y = "REFUSED";
      };
    };
  };
}
