# ONE CLASS IS READ ALONE (den-hoag-7z9yc). A node's `classes` is keyed by every declared delivery
# class, `[ ]` where a class has no content there, so reading one class asks each element about that
# class alone: `x = [ { nixos = ..; } ({ user, .. }: { home = mkIf user.wantsHome ..; }) ]` does not
# open the home condition when nixos is read. Each condition below is a catchable `throw`, so a row
# says whether the read opened it. `h1` holds the users `ann` and `bob`; `s` is a node that reaches
# only static content (the shared path).
{
  genDelivery,
  aspects,
  genMerge,
  nixpkgs,
  ...
}:
let
  inherit (nixpkgs) lib;
  fx = import ../forward-fixture.nix { inherit genDelivery lib; };
  inherit (aspects) guard pred;
  hostOf = {
    ann = "h1";
    bob = "h1";
  };
  hosts = [
    "h1"
    "s"
  ];
  users = builtins.attrNames hostOf;
  nodes = hosts ++ users;
  src = kind: n: "${kind}:${builtins.hashString "sha256" "${kind}/${n}"}";
  marks = n: { marks = [ n ]; };
  marksOf =
    modules:
    builtins.concatStringsSep " " (
      builtins.sort builtins.lessThan
        (lib.evalModules {
          modules = [
            {
              options.marks = lib.mkOption {
                type = lib.types.listOf lib.types.str;
                default = [ ];
              };
            }
          ]
          ++ modules;
        }).config.marks
    );
  opens = v: !(builtins.tryEval (builtins.deepSeq v v)).success;
  cnf = {
    nodeKinds = [
      "host"
      "user"
    ];
    keySemantics.nixos.category = "class";
    keySemantics.home.category = "class";
    keySemantics.extra.category = "class";
    moduleArgs = {
      lib = true;
      config = true;
      options = true;
    };
  };
  entity = parent: key: identity: {
    inherit parent key identity;
    marked = false;
    bindings = { };
  };
  # `x` is listed by `h1` (and by its users); `y` holds only static content and is listed by `s`
  projected =
    {
      x,
      y,
      deliveryClasses ? { },
    }:
    let
      values =
        (genMerge.evalModuleTree { } (
          [ ((aspects.mkAspectSchema cnf).mkAspectModule { }) ]
          ++ map (v: { aspects.x = v; }) x
          ++ map (v: { aspects.y = v; }) y
          ++ [ { aspects.main.includes = [ "x" ]; } ]
        )).config;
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
            lib.genAttrs [ "h1" "ann" "bob" ] (n: {
              members = [ "main" ];
              sources =
                if hostOf ? ${n} then
                  {
                    host = src "host" hostOf.${n};
                    user = src "user" n;
                  }
                else
                  { host = src "host" n; };
            })
          );
    in
    genDelivery.project {
      selectNodes =
        _:
        lib.genAttrs [ "h1" "ann" "bob" ] (_: {
          aspects = [ "main" ];
        })
        // {
          s.aspects = [ "y" ];
        };
      inherit instances deliveryClasses;
    } cnf values;
  user = body: guard (pred.has "user") body;
  shut = throw "one-class-is-read-alone: the home condition was opened";
  # the C2 program: a plain nixos definition beside a function of the user whose home is conditional
  program = {
    x = [
      { nixos = marks "p"; }
      (user {
        home = genMerge.mkIf shut (marks "hm");
        nixos = marks "k";
      })
    ];
    y = [
      { nixos = marks "q"; }
      { home = genMerge.mkIf shut (marks "hq"); }
    ];
  };
  # the same with every condition true: the two views give the same lists
  open = {
    x = [
      { nixos = marks "p"; }
      (user {
        home = marks "hm";
        nixos = marks "k";
      })
    ];
    y = [
      { nixos = marks "q"; }
      { home = marks "hq"; }
    ];
  };
in
{
  flake.tests.one-class-is-read-alone = {
    # What `forward` writes into an entry keeps its provenance: each
    # `elementIds` row stays the entry's own (its ids `e:`-prefixed here, so an `occurrenceIds` row in
    # its place reads differently), each class's list, `elementIds` row and `occurrenceIds` row stay
    # aligned, the class keys are the declared and received ones, a receiver-local key (`mark`) and the
    # bindings pass through, and the receiver's own value outranks the forwarded `mkDefault`
    # (`spindle = "receiver"`).
    # RED where the rewrite writes `occurrenceIds` as `elementIds` (`[ "own" null ]` at `pewter`).
    test-forward-keeps-provenance-and-receiver-keys =
      let
        given = fx.cellsToProjected {
          pewter.c = [
            [
              "own"
              (fx.own "pewter")
            ]
          ];
          damask.s = [
            [
              "o1"
              fx.mA
            ]
          ];
          loom.c = [
            [
              "o2"
              (fx.own "loom")
            ]
          ];
        };
        local = given // {
          nodes = builtins.mapAttrs (
            n: e:
            e
            // {
              elementIds = builtins.mapAttrs (_: map (i: "e:${i}")) e.elementIds;
              mark = "m-${n}";
            }
          ) given.nodes;
        };
        run =
          projected:
          let
            f = genDelivery.forward {
              routes.c.pewter = [
                (fx.route {
                  name = "fw";
                  order = [ 0 ];
                  from = {
                    class = "s";
                    node = "damask";
                  };
                })
              ];
            } fx.terminals projected;
            occ = f.projected.occurrenceIds;
          in
          {
            nodes = builtins.mapAttrs (n: e: {
              classKeys = builtins.attrNames e.classes;
              elementIds = e.elementIds;
              occurrenceIds = occ.${n};
              aligned = builtins.all (
                c:
                builtins.length e.classes.${c} == builtins.length e.elementIds.${c}
                && builtins.length e.classes.${c} == builtins.length occ.${n}.${c}
              ) (builtins.attrNames e.classes);
              inherit (e) mark;
              bound = e.bindings.node.name;
            }) f.projected.nodes;
            pewter = (genDelivery.realize { } fx.terminals f.projected).c.pewter;
          };
      in
      {
        expr = run local;
        expected = {
          nodes = {
            pewter = {
              classKeys = [ "c" ];
              elementIds.c = [
                "e:own"
                null
              ];
              occurrenceIds.c = [
                "own"
                null
              ];
              aligned = true;
              mark = "m-pewter";
              bound = "pewter";
            };
            damask = {
              classKeys = [ "s" ];
              elementIds.s = [ ];
              occurrenceIds.s = [ ];
              aligned = true;
              mark = "m-damask";
              bound = "damask";
            };
            loom = {
              classKeys = [ "c" ];
              elementIds.c = [ "e:o2" ];
              occurrenceIds.c = [ "o2" ];
              aligned = true;
              mark = "m-loom";
              bound = "loom";
            };
          };
          pewter.pewter = {
            thread = "A\nR";
            spindle = "receiver";
          };
        };
      };
    # RED where a read of nixos asks every element about every class. The control: reading home opens it.
    test-reading-nixos-opens-no-other-class = {
      expr =
        let
          p = projected program;
        in
        {
          read = builtins.mapAttrs (n: _: opens p.nodes.${n}.classes.nixos) p.nodes;
          answers = builtins.mapAttrs (n: _: marksOf p.nodes.${n}.classes.nixos) p.nodes;
          home = builtins.mapAttrs (n: _: opens p.nodes.${n}.classes.home) p.nodes;
        };
      expected = {
        read = {
          h1 = false;
          ann = false;
          bob = false;
          s = false;
        };
        answers = {
          h1 = "k k p";
          ann = "k p";
          bob = "k p";
          s = "q";
        };
        home = {
          h1 = true;
          ann = true;
          bob = true;
          s = true;
        };
      };
    };
    # Every declared class is a key, and a class with no content there is `[ ]`; the lists of the
    # classes with content are what the nodes reach.
    test-the-same-lists-keyed-by-every-declared-class = {
      expr =
        let
          p = projected open;
        in
        builtins.mapAttrs (n: e: {
          keys = builtins.attrNames e.classes;
          answers = builtins.mapAttrs (_: marksOf) e.classes;
          extra = e.classes.extra;
        }) p.nodes;
      expected =
        let
          row = home: nixos: {
            keys = [
              "extra"
              "home"
              "nixos"
            ];
            answers = {
              extra = "";
              inherit home nixos;
            };
            extra = [ ];
          };
        in
        {
          h1 = row "hm hm" "k k p";
          ann = row "hm" "k p";
          bob = row "hm" "k p";
          s = row "hq" "q";
        };
    };
    # Two authored classes with content landing in one delivery class refuse there, and only there.
    test-a-collision-stops-only-its-own-class = {
      expr =
        let
          p = projected (
            open
            // {
              deliveryClasses = lib.genAttrs nodes (_: {
                home = "extra";
              });
              y = open.y ++ [ { extra = marks "e"; } ];
            }
          );
        in
        {
          nixos = opens p.nodes.s.classes.nixos;
          extra = opens p.nodes.s.classes.extra;
          keys = builtins.attrNames p.nodes.s.classes;
        };
      expected = {
        nixos = false;
        extra = true;
        keys = [
          "extra"
          "nixos"
        ];
      };
    };
  };
}
