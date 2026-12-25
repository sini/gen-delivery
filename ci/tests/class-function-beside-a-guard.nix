# A CLASS FUNCTION BESIDE A GUARD (den-hoag-0f82s). An aspect with a guard among its definitions is delivered through
# its instances, and a class function of another definition cannot be delivered there yet: the reader is refused. Where a
# priority on `includes` outranks the function, the aspect used to be served without it and without a message. There the
# function's own slot speaks for it: its class is refused, only where the class still holds the slot, and only for a
# reader the function would have said something to.
#
# The table entries, slots and functions are written by hand, as gen-rules hands them over. A row is what one host reads
# of two classes.
{
  genDelivery,
  aspects,
  genMerge,
  lib,
  term,
  ...
}:
let
  t = genMerge.types;
  inherit (genMerge)
    evalModuleTree
    mkForce
    mkIf
    mkMerge
    mkOption
    ;
  inherit (aspects) guard pred tableMount;
  mount = {
    key = tableMount;
    options.loom = mkOption {
      type = t.defineType {
        name = "table";
        mergeDefs = _: defs: { handed = builtins.concatMap (d: d.value.handed or [ ]) defs; };
      };
      default = { };
    };
  };
  # a module that forces the list of every unnamed part
  forcesParts =
    { name, ... }:
    {
      config =
        mkIf
          (
            !(builtins.elem name [
              "main"
              "other"
              "a"
            ])
          )
          {
            includes = mkForce [ "a" ];
          };
    };
  mark = n: { marks = [ n ]; };
  own = guard (pred.has "host") {
    nixos = mark "o";
    home = mark "m";
  };
  # a definition with a function at `nixos` that reads `coord`; `wrap` stands around it at the class key
  fnWith =
    {
      coord ? "host",
      wrap ? (x: x),
      args ? { },
      says ? (_: mark "h"),
    }:
    includes: {
      nixos = wrap { key = "slot:h"; };
      inherit includes;
      loom.handed = [
        {
          inherit includes;
          nodes = [
            (
              guard (pred.has coord) {
                nixos = wrap {
                  __lift = "slot:h";
                  __functionArgs = args;
                  __functor = _: says;
                };
              }
              // {
                slot = "h";
                holds = {
                  class = "nixos";
                  slot = "slot:h";
                  reads.${coord} = false;
                };
              }
            )
          ];
        }
      ];
    };
  fn = fnWith { };
  force = mkForce [ "a" ];
  src = "entity:${builtins.hashString "sha256" "box"}";
  gotWith =
    {
      modules ? [ ],
      relation ? (r: r),
      # what is read of the class's configuration
      look ? (c: builtins.concatStringsSep " " c.marks),
      # the module system that evaluates the class
      evaluate ? (
        modules:
        (evalModuleTree { } (
          [
            {
              options.marks = mkOption {
                type = t.listOf t.str;
                default = [ ];
              };
            }
            {
              options.box = mkOption {
                type = t.attrs;
                default = { };
              };
              options.many = mkOption {
                type = t.attrsOf (
                  t.submodule {
                    options.x = mkOption {
                      type = t.str;
                      default = "-";
                    };
                    options.y = mkOption {
                      type = t.str;
                      default = "-";
                    };
                  }
                );
                default = { };
              };
            }
            {
              options.flag = mkOption {
                type = t.bool;
                default = false;
              };
            }
          ]
          ++ modules
        )).config
      ),
    }:
    defs:
    let
      cnf = {
        keySemantics = {
          nixos.category = "class";
          home.category = "class";
        };
        nodeKinds = {
          host = true;
          user = true;
        };
        aspectModules = [ mount ] ++ modules;
      };
      values =
        (evalModuleTree { } (
          [
            ((aspects.mkAspectSchema cnf).mkAspectModule { })
            {
              options.hosts = mkOption {
                type = t.attrsOf t.raw;
                default = { };
              };
              config.hosts.box.aspects = [ "main" ];
              config.aspects.a.nixos = mark "a";
            }
          ]
          ++ defs
        )).config;
      p = genDelivery.project {
        selectNodes = v: v.hosts;
        instances = relation (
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
            }
        );
      } cnf values;
      read =
        class:
        let
          r = builtins.tryEval (look (evaluate (p.nodes.box.classes.${class} or [ ])));
        in
        if r.success then r.value else "refused";
    in
    "${read "nixos"} / ${read "home"}";
  main = map (d: {
    aspects.main = d;
  });
  got = defs: gotWith { } (main ([ own ] ++ defs));
  part = d: { includes = [ d ]; };
  copy =
    f: includes:
    gotWith { } [
      { aspects.other = fn includes; }
      ({ config, ... }: { aspects.main = f config.aspects.other; })
    ];
  # One option `p`, read by gen-merge's or by nixpkgs' module system: `own` is a guard's value for it, `says` the
  # function's, which a forced list outranks.
  readBy = {
    gen =
      type: default: modules:
      (evalModuleTree { } ([ { options.p = mkOption { inherit type default; }; } ] ++ modules)).config;
    nixpkgs =
      type: default: modules:
      (lib.evalModules {
        modules = [ { options.p = lib.mkOption { inherit type default; }; } ] ++ modules;
      }).config;
  };
  optionAt =
    evaluate: look: own: says:
    builtins.head (
      lib.splitString " / " (
        gotWith { inherit evaluate look; } (main [
          (guard (pred.has "host") { nixos = own; })
          (fnWith { says = _: says; } (mkForce [ ]))
        ])
      )
    );
  # a merge put in the place of a type's own: it hands the first definition on as it is
  handsOn = _: defs: (builtins.head defs).value;
  # the same in nixpkgs' present form of a merge, a set
  handsOnV2 = {
    __functor =
      self: loc: defs:
      (self.v2 { inherit loc defs; }).value;
    v2 =
      { loc, defs }:
      {
        headError = null;
        value = handsOn loc defs;
        valueMeta = { };
      };
  };
  # A fleet of two hosts with two users each, every one of which lists `main`: the text each reads at `p`.
  hostOf = {
    ann = "igloo";
    bob = "igloo";
    cyd = "iceberg";
    dan = "iceberg";
  };
  fleet =
    main:
    let
      cnf = {
        keySemantics.nixos.category = "class";
        nodeKinds = {
          host = true;
          user = true;
        };
        aspectModules = [ mount ];
        ref =
          { id, context, ... }:
          {
            right = {
              output.nixos = {
                __lift = "slot:h";
                __functionArgs = { };
                __functor = _: _: { p = context.${builtins.head (builtins.fromJSON id).declared.reads}.name; };
              };
              scope = { };
            };
          };
      };
      names = [
        "igloo"
        "iceberg"
      ]
      ++ builtins.attrNames hostOf;
      isUser = n: hostOf ? ${n};
      id = n: "entity:${builtins.hashString "sha256" n}";
      at = f: lib.genAttrs names f;
      values =
        (evalModuleTree { } (
          [
            ((aspects.mkAspectSchema cnf).mkAspectModule { })
            {
              options.nodes = mkOption {
                type = t.attrsOf t.raw;
                default = { };
              };
              config.nodes = at (_: {
                aspects = [ "main" ];
              });
            }
          ]
          ++ map (d: { aspects.main = d; }) main
        )).config;
      p = genDelivery.project {
        selectNodes = v: v.nodes;
        instances =
          aspects.instancesFor cnf values.aspects
            {
              suppliers = lib.mapAttrs' (n: _: {
                name = id n;
                value = if isUser n then { user.name = n; } else { host.name = n; };
              }) (at (_: null));
              containment = at (n: {
                parent = hostOf.${n} or null;
                key = if isUser n then "user" else "host";
                identity = id n;
                marked = false;
                bindings = { };
              });
            }
            (
              at (n: {
                members = [ "main" ];
                sources =
                  if isUser n then
                    {
                      host = id hostOf.${n};
                      user = id n;
                    }
                  else
                    { host = id n; };
              })
            );
      } cnf values;
      read =
        n:
        let
          v =
            builtins.tryEval
              (readBy.nixpkgs lib.types.str "-" (
                [ { options.q = lib.mkOption { type = lib.types.int; }; } ] ++ p.nodes.${n}.classes.nixos
              )).p;
        in
        if v.success then v.value else "refused";
    in
    at read;
  # A function that says the name of its reader's `coord`, outranked by a forced list. A guard's body is data, so what
  # reads a coordinate is a reference, resolved by the framework's door (`ref`).
  naming = coord: {
    nixos.key = "slot:h";
    includes = mkForce [ ];
    loom.handed = [
      {
        includes = mkForce [ ];
        nodes = [
          (
            guard (pred.has coord) (
              term.ref (
                builtins.toJSON {
                  declared = {
                    reads = [ coord ];
                    site = "named";
                  };
                }
              )
            )
            // {
              slot = "h";
              holds = {
                class = "nixos";
                slot = "slot:h";
                reads.${coord} = false;
              };
            }
          )
        ];
      }
    ];
  };
  isOne = c: if (c.p.a or 0) == 1 then "is one" else "is not one";
in
{
  flake.tests.class-function-beside-a-guard = {
    # RED on the lists' own merge (main): `a o / m`, the function gone without a message.
    test-only-the-class-of-an-outranked-function-is-refused = {
      expr = {
        same = got [ (fn force) ];
        elsewhere = got [
          (fn [ ])
          { includes = force; }
        ];
        inPart = got [ (part (fn force)) ];
        # a guard with a list of its own: the sites are read off the fired body
        inPartOfFired = gotWith { } (main [
          (guard (pred.has "host") {
            home = mark "m";
            includes = [ "a" ];
          })
          (part (fn force))
        ]);
        # `other` has no guard of its own: only `main`, which has one, lists it
        named = gotWith { } (
          [ { aspects.other = fn force; } ]
          ++ main [
            own
            { includes = [ "other" ]; }
          ]
        );
        moduleForce = gotWith { modules = [ forcesParts ]; } (main [
          own
          (part (fn [ ]))
        ]);
      };
      expected = {
        same = "refused / m";
        elsewhere = "refused / m";
        inPart = "refused / m";
        inPartOfFired = "refused / m";
        # a guard of `other`, listed under a bound occurrence: minted there, so the slot is filled
        named = "a h o / m";
        moduleForce = "refused / m";
      };
    };
    # The class value settles a condition and a priority on the class, wherever the function stands.
    test-a-function-its-class-does-not-hold-refuses-nothing = {
      expr = {
        off = got [ (fnWith { wrap = mkIf false; } force) ];
        offInPart = got [ (part (fnWith { wrap = mkIf false; } force)) ];
        offInMerge = got [ (part (fnWith { wrap = x: mkMerge [ (mkIf false x) ]; } force)) ];
        offNamed = gotWith { } (
          [ { aspects.other = fnWith { wrap = mkIf false; } force; } ]
          ++ main [
            own
            { includes = [ "other" ]; }
          ]
        );
        classForce = got [
          (fn force)
          { nixos = mkForce (mark "x"); }
        ];
        classEmptied = got [
          (fn force)
          { nixos = mkForce { }; }
        ];
      };
      expected = {
        off = "a o / m";
        offInPart = "a o / m";
        offInMerge = "a o / m";
        offNamed = "a o / m";
        classForce = "a x / m";
        classEmptied = "a / m";
      };
    };
    # What a function says to this reader is asked where the class's own arguments are known.
    test-a-function-that-says-nothing-here-refuses-nothing = {
      expr = {
        empty = got [ (fnWith { says = _: { }; } force) ];
        off = got [ (fnWith { says = _: mkIf false (mark "h"); } force) ];
        offOption = got [ (fnWith { says = _: { marks = mkIf false [ "h" ]; }; } force) ];
        # the condition reads the configuration the function is a part of
        byArgument = got [
          (fnWith {
            args.config = false;
            says = { config, ... }: mkIf config.flag (mark "h");
          } force)
        ];
        # no user at this host or below it
        noReader = got [ (fnWith { coord = "user"; } force) ];
        # an empty list defines nothing, as an empty set does
        emptyList = got [ (fnWith { says = _: { marks = [ ]; }; } force) ];
      };
      expected = {
        empty = "a o / m";
        off = "a o / m";
        offOption = "a o / m";
        byArgument = "a o / m";
        noReader = "a o / m";
        emptyList = "a o / m";
      };
    };
    # What another definition outranks where the target merges them, at an option or below one, was never read. RED on the
    # first form of this refusal: the module system looked for the value's priority and met the refusal.
    test-an-outranked-value-refuses-nothing = {
      expr =
        let
          at =
            look: own: says:
            gotWith { inherit look; } (main [
              (guard (pred.has "host") { nixos = own; })
              (fnWith { says = _: says; } (mkForce [ ]))
            ]);
          x = c: c.many.k.x or "none";
        in
        {
          atOption = at (c: toString c.marks) { marks = mkForce [ "o" ]; } (mark "h");
          belowOption = at x { many.k.x = mkForce "o"; } { many.k.x = "h"; };
          wholeEntry = at x { many.k = mkForce { x = "o"; }; } { many.k.x = "h"; };
          # beside it, a value nothing outranks
          besideIt = at (c: c.many.k.y or "none") { many.k.x = mkForce "o"; } {
            many.k = {
              x = "h";
              y = "h";
            };
          };
        };
      expected = {
        atOption = "o / ";
        belowOption = "o / none";
        wholeEntry = "o / none";
        besideIt = "h / none";
      };
    };
    # A type that does not look into its value would hand a wrapper on, and a comparison would answer. RED where the
    # refusal stands under a priority everywhere.
    test-a-refusal-is-never-handed-on-as-a-value = {
      expr = gotWith { look = c: if c.box.a or 1 == 1 then "is one" else "is not"; } (main [
        own
        (fnWith { says = _: { box.a = 1; }; } force)
      ]);
      expected = "refused / is one";
    };
    # E1. A type keeps its name when its merge is replaced, and such a merge hands a wrapper on: `p.a == 1` would answer,
    # and wrongly. RED where a type is followed by its name alone (`merge`), for a merge that is a set (`v2`), or for having
    # `mergeDefs` (`mergeDefs`). `leaf`: the guard says the same, and the merge would give the function's value, unjudged.
    test-a-type-with-a-replaced-merge-is-not-followed = {
      expr =
        let
          np =
            type: default:
            optionAt (readBy.nixpkgs (type // { merge = handsOn; }) default) isOne { } { p.a = 1; };
          gen =
            type: default:
            optionAt (readBy.gen (type // { mergeDefs = handsOn; }) default) isOne { } { p.a = 1; };
          both = type: default: optionAt (readBy.nixpkgs type default) isOne { p.a = 1; } { p.a = 1; };
          ints = lib.types.attrsOf lib.types.int;
          leaf = type: optionAt (readBy.nixpkgs type 0) (c: toString c.p) { p = 1; } { p = 1; };
        in
        {
          v2 = {
            attrsOf = both (ints // { merge = handsOnV2; }) { };
            either = both (lib.types.either lib.types.int ints // { merge = handsOnV2; }) 0;
          };
          # the type's name on a type made by hand: `mkOptionType` writes the merge in nixpkgs' own file
          named = {
            nullOr = both (lib.mkOptionType {
              name = "nullOr";
              merge = handsOn;
              nestedTypes.elemType = ints;
            }) null;
            attrsOf = both (lib.mkOptionType {
              name = "attrsOf";
              merge = handsOnV2;
              nestedTypes.elemType = lib.types.int;
            }) { };
          };
          genInNixpkgs = {
            attrsOf = both (t.attrsOf t.int // { merge = handsOn; }) { };
            nullOr = both (t.nullOr (t.attrsOf t.int) // { merge = handsOn; }) null;
          };
          leaf = {
            replaced = leaf (lib.types.int // { merge = _: builtins.foldl' (n: d: n + d.value) 0; });
            named = leaf (
              lib.mkOptionType {
                name = "int";
                merge = _: builtins.foldl' (n: d: n + d.value) 0;
              }
            );
            gen = leaf (t.int // { merge = _: builtins.foldl' (n: d: n + d.value) 0; });
          };
          merge = {
            nullOr = np (lib.types.nullOr ints) null;
            attrsOf = np (lib.types.attrsOf lib.types.int) { };
            lazyAttrsOf = np (lib.types.lazyAttrsOf lib.types.int) { };
            either = np (lib.types.either lib.types.int (lib.types.attrsOf lib.types.int)) 0;
          };
          mergeDefs = {
            attrsOf = gen (t.attrsOf t.int) { };
            lazyAttrsOf = gen (t.lazyAttrsOf t.int) { };
            either = gen (t.either t.int (t.attrsOf t.int)) 0;
            nullOr = gen (t.nullOr (t.attrsOf t.int)) null;
          };
        };
      expected = {
        v2 = {
          attrsOf = "refused";
          either = "refused";
        };
        named = {
          nullOr = "refused";
          attrsOf = "refused";
        };
        genInNixpkgs = {
          attrsOf = "refused";
          nullOr = "refused";
        };
        leaf = {
          replaced = "refused";
          named = "refused";
          gen = "refused";
        };
        merge = {
          nullOr = "refused";
          attrsOf = "refused";
          lazyAttrsOf = "refused";
          either = "refused";
        };
        mergeDefs = {
          attrsOf = "refused";
          lazyAttrsOf = "refused";
          either = "refused";
          nullOr = "refused";
        };
      };
    };
    # E2. Below `either`, a set that one side refuses is merged by the other: every settings option of a JSON or TOML
    # file from its second level down. RED where `either` is not followed: `beaten` is refused. `lost` is what main lost.
    test-an-outranked-value-below-a-settings-type-refuses-nothing = {
      expr =
        let
          # as `pkgs.formats.json`'s
          json =
            let
              value = lib.types.nullOr (
                lib.types.oneOf [
                  lib.types.bool
                  lib.types.int
                  lib.types.float
                  lib.types.str
                  lib.types.path
                  (lib.types.attrsOf value)
                  (lib.types.listOf value)
                ]
              );
            in
            value;
          at = key: optionAt (readBy.nixpkgs json { }) (c: toString (c.p.section.${key} or "none"));
          gen = optionAt (readBy.gen (t.either t.int (t.attrsOf t.int)) 0) (c: toString (c.p.a or "none"));
        in
        {
          beaten = at "key" { p.section.key = lib.mkForce 2; } { p.section.key = 1; };
          lost = at "other" { p.section.key = lib.mkForce 2; } { p.section.other = 1; };
          beatenInGen = gen { p.a = mkForce 2; } { p.a = 1; };
          lostInGen = gen { p.a = 2; } { p.a = 1; };
        };
      expected = {
        beaten = "2";
        lost = "1";
        beatenInGen = "2";
        lostInGen = "refused";
      };
    };
    # Two types do not show a merge put in the place of their own: gen-merge publishes a submodule option with its original
    # type, and nixpkgs' `addCheck` writes a merge of its own around one that is a set. What such a merge hands on is the
    # value itself, for it stands without a wrapper. RED where it stands under a priority. The last five are TODAY'S
    # BEHAVIOUR, AND WRONG: a value whose place counts, a text or a float for nixpkgs, and
    # any value below a gen-merge submodule with a function among its modules needs its wrapper, and a comparison answers.
    test-a-merge-that-does-not-show-is-handed-the-value =
      let
        submodule =
          look:
          optionAt (readBy.gen (
            t.submodule {
              options = {
                a = mkOption {
                  type = t.int;
                  default = 0;
                };
                s = mkOption {
                  type = t.str;
                  default = "";
                };
                l = mkOption {
                  type = t.listOf t.int;
                  default = [ ];
                };
              };
            }
            // {
              mergeDefs = handsOn;
            }
          ) { }) look;
        around =
          elem:
          optionAt (
            readBy.nixpkgs (lib.types.addCheck (lib.types.attrsOf elem // { merge = handsOnV2; }) (_: true)) { }
          );
        checked = around lib.types.int isOne;
        is =
          k: v: c:
          if (c.p.${k} or null) == v then "is" else "is not";
      in
      {
        expr = {
          same = submodule isOne { p.a = 1; } { p.a = 1; };
          alone = submodule isOne { } { p.a = 1; };
          text = submodule (is "s" "x") { p.s = "x"; } { p.s = "x"; };
          checked = checked { p.a = 1; } { p.a = 1; };
          list = submodule (is "l" [ 1 ]) { p.l = [ 1 ]; } { p.l = [ 1 ]; };
          checkedText = around lib.types.str (is "a" "x") { p.a = "x"; } { p.a = "x"; };
          checkedFloat = around lib.types.float (is "a" 1.5) { p.a = 1.5; } { p.a = 1.5; };
          namedModule = optionAt (readBy.gen (
            t.submodule (
              { name, ... }:
              {
                options.a = mkOption {
                  type = t.int;
                  default = 0;
                };
              }
            )
            // {
              mergeDefs = handsOn;
            }
          ) { }) isOne { p.a = 1; } { p.a = 1; };
          checkedList = around (lib.types.listOf lib.types.int) (is "a" [ 1 ]) { p.a = [ 1 ]; } {
            p.a = [ 1 ];
          };
        };
        expected = {
          same = "is one";
          alone = "is one";
          text = "is";
          checked = "is one";
          list = "is not";
          checkedText = "is not";
          checkedFloat = "is not";
          namedModule = "is not one";
          checkedList = "is not";
        };
      };
    # gen-merge builds a nixpkgs type with a module set anew, so its merge is written in gen-merge. RED where only the file
    # is asked. What stands below an `either` is not built anew: RED (`beside...`) where such a type is trusted there too.
    test-a-nixpkgs-submodule-read-by-gen-merge-is-followed = {
      expr =
        let
          T = lib.types;
          sub = T.submodule {
            options.a = lib.mkOption {
              type = T.int;
              default = 0;
            };
          };
          replaced =
            T.submodule {
              options.a = lib.mkOption {
                type = T.listOf T.int;
                default = [ ];
              };
            }
            // {
              merge = handsOn;
            };
          a = c: toString (c.p.a or "none");
          ka = c: toString (c.p.k.a or "none");
          at = type: default: look: put: {
            beaten = optionAt (readBy.gen type default) look (put (mkForce 1)) (put 2);
            same = optionAt (readBy.gen type default) look (put 1) (put 1);
          };
          list =
            read: default: type:
            optionAt (read type default) (c: if (c.p.a or null) == [ 1 ] then "is" else "is not")
              { p.a = [ 1 ]; }
              {
                p.a = [ 1 ];
              };
        in
        {
          own = at sub { } a (v: {
            p.a = v;
          });
          entry = at (T.attrsOf sub) { } ka (v: {
            p.k.a = v;
          });
          orNull = at (T.nullOr sub) null a (v: {
            p.a = v;
          });
          besideInNixpkgs = list readBy.nixpkgs 0 (T.either T.int replaced);
          besideInGen = list readBy.gen 0 (T.either T.int replaced);
          besideEntry = optionAt (readBy.nixpkgs (T.either T.int (T.attrsOf replaced)) 0) (
            c: if (c.p.k.a or null) == [ 1 ] then "is" else "is not"
          ) { p.k.a = [ 1 ]; } { p.k.a = [ 1 ]; };
        };
      expected =
        let
          one = {
            beaten = "1";
            same = "1";
          };
        in
        {
          own = one;
          entry = one;
          orNull = one;
          besideInNixpkgs = "refused";
          besideInGen = "refused";
          besideEntry = "refused";
        };
    };
    # An empty text is one more in a joined text, a separator, unless nothing else is there. RED where it is refused
    # (`only`), and where it is handed on unasked (`besideText`, `twice`).
    test-an-empty-text-alone-is-the-options-value = {
      expr =
        let
          T = lib.types;
          see = c: builtins.toJSON c.p;
          at = type: optionAt (readBy.nixpkgs type "-") see;
          counted = T.lines // {
            merge = _: defs: toString (builtins.length defs);
          };
        in
        {
          only = at T.lines { } { p = ""; };
          separator = at (T.separatedString "-") { } { p = ""; };
          before = at T.lines { } { p = lib.mkBefore ""; };
          forced = at T.lines { p = "a"; } { p = lib.mkForce ""; };
          counted = at counted { } { p = ""; };
          besideText = at T.lines { p = "a"; } { p = ""; };
          besideBefore = at T.lines { p = lib.mkAfter "a"; } { p = lib.mkBefore ""; };
          twice = at T.lines { } (
            lib.mkMerge [
              { p = ""; }
              { p = ""; }
            ]
          );
          besideCounted = at counted { p = "a"; } { p = ""; };
        };
      expected = {
        only = "\"\"";
        separator = "\"\"";
        before = "\"\"";
        forced = "\"\"";
        counted = "\"1\"";
        besideText = "refused";
        besideBefore = "refused";
        twice = "refused";
        besideCounted = "refused";
      };
    };
    # What a submodule says of itself in advance is said under a name that is not the entry's: here `str`, where the
    # target has `lines`, and a text handed on would be joined in silence. nixpkgs' submodule is asked where it stands. Where
    # that can't be (gen-merge's own, and below an `either`), a submodule with a function among its modules takes no value.
    # RED where the answer given in advance is believed.
    test-a-type-that-hangs-on-the-name-is-the-targets = {
      expr =
        let
          T = lib.types;
          byName = T.submodule (
            { name, ... }:
            {
              options.a = lib.mkOption {
                type = if name == "x" then T.lines else T.str;
                default = "";
              };
            }
          );
          byConfig = T.submodule (
            { config, ... }:
            {
              options.on = lib.mkOption {
                type = T.bool;
                default = false;
              };
              options.a = lib.mkOption {
                type = if config.on then T.lines else T.str;
                default = "";
              };
            }
          );
          open = T.submodule (
            { name, ... }:
            {
              freeformType = T.attrsOf T.str;
              options.a = lib.mkOption {
                type = if name == "x" then T.lines else T.str;
                default = "";
              };
            }
          );
          genNamed = t.submodule (
            { name, ... }:
            {
              options.a = mkOption {
                type = t.str;
                default = name;
              };
            }
          );
          at =
            read: type: k: own: says:
            optionAt (read type { }) (c: c.p.${k}.a or "none") { p.${k} = own; } { p.${k} = says; };
          np = type: at readBy.nixpkgs (T.attrsOf type);
          b.a = "b";
          a.a = "a";
        in
        {
          name = np byName "x" b a;
          config = np byConfig "x" (b // { on = true; }) a;
          open = np open "x" b a;
          orNull = np (T.nullOr byName) "x" b a;
          either = np (T.either T.int byName) "x" b a;
          inGen = at readBy.gen (T.attrsOf byName) "x" b a;
          # another name, where the option is a `str`
          str = np byName "y" a a;
          strOpen = np open "y" a a;
          strOrNull = np (T.nullOr byName) "y" a a;
          strInGen = at readBy.gen (T.attrsOf byName) "y" a a;
          strEither = np (T.either T.int byName) "y" a a;
          genSame = at readBy.gen (t.attrsOf genNamed) "y" a a;
          genBeaten = at readBy.gen (t.attrsOf genNamed) "y" { a = mkForce "b"; } a;
        };
      expected = {
        name = "refused";
        config = "refused";
        open = "refused";
        orNull = "refused";
        either = "refused";
        inGen = "refused";
        str = "a";
        strOpen = "a";
        strOrNull = "a";
        strInGen = "a";
        strEither = "refused";
        genSame = "refused";
        genBeaten = "b";
      };
    };
    # In a `submoduleWith` type a set is a module, unless the type says `shorthandOnlyDefinesConfig`: home-manager's
    # `users.<name>` is of that kind. RED where the function's part is read as definitions alone: `config` and `imports`
    # become names, one more beside a freeform type (`free`), else a message that does not name the function.
    test-a-part-that-is-a-module-is-read-as-one =
      let
        T = lib.types;
        int = lib.mkOption {
          type = T.int;
          default = 0;
        };
        holding = {
          modules = [
            {
              options.a = int;
              options.c = int;
            }
          ];
        };
        module = T.submoduleWith holding;
        open = {
          modules = [
            {
              freeformType = T.attrsOf T.json;
              options.a = int;
            }
          ];
        };
        see = c: builtins.toJSON c.p;
        at =
          type: own: says:
          optionAt (readBy.nixpkgs type { }) see { p = own; } { p = says; };
        part = at module { a = 1; };
        free = at (T.submoduleWith open) { a = 1; };
        short = at (T.submoduleWith (open // { shorthandOnlyDefinesConfig = true; })) { a = 1; };
      in
      {
        expr = {
          config = part { config.c = 1; };
          same = part { config.a = 1; };
          imports = part { imports = [ { c = 1; } ]; };
          require = part { require = [ { c = 1; } ]; };
          deep = part { imports = [ ({ config, ... }: { imports = [ { config.c = config.a; } ]; }) ]; };
          onlyOptions = part { options.z = int; };
          ownOption = part {
            options.z = int;
            config.z = 6;
          };
          ofItself = part {
            _file = "x";
            key = "x";
            disabledModules = [ ];
            c = 1;
          };
          args = part {
            _module.check = false;
            c = 1;
          };
          around = part (
            lib.mkMerge [
              (lib.mkIf true { config.c = 1; })
              (lib.mkIf false { config.a = 2; })
            ]
          );
          inside = part {
            config = lib.mkMerge [
              { c = 1; }
              (lib.mkIf false { a = 2; })
            ];
          };
          beaten = at module { a = lib.mkForce 1; } { config.a = 2; };
          other = part { config.a = 2; };
          free = free { config.a = 1; };
          freeImports = free { imports = [ { b = 1; } ]; };
          inEither = at (T.either T.int (T.submoduleWith open)) { a = 1; } { config.b = 1; };
          inGen = optionAt (readBy.gen (T.attrsOf module) { }) see { p.x.a = 1; } {
            p.x.imports = [ { c = 1; } ];
          };
          # there a set holds definitions alone
          short = short { config.b = 1; };
          submodule = at (T.submodule { options.config = int; }) { } { config = 2; };
          function = part (_: {
            c = 1;
          });
        };
        expected = {
          config = ''{"a":1,"c":1}'';
          same = ''{"a":1,"c":0}'';
          imports = ''{"a":1,"c":1}'';
          require = ''{"a":1,"c":1}'';
          deep = ''{"a":1,"c":1}'';
          onlyOptions = ''{"a":1,"c":0,"z":0}'';
          ownOption = ''{"a":1,"c":0,"z":6}'';
          ofItself = ''{"a":1,"c":1}'';
          args = ''{"a":1,"c":1}'';
          around = ''{"a":1,"c":1}'';
          inside = ''{"a":1,"c":1}'';
          beaten = ''{"a":1,"c":0}'';
          other = "refused";
          free = ''{"a":1}'';
          freeImports = ''{"a":1,"b":1}'';
          inEither = ''{"a":1,"b":1}'';
          inGen = ''{"x":{"a":1,"c":1}}'';
          short = ''{"a":1,"config":{"b":1}}'';
          submodule = ''{"config":2}'';
          function = ''{"a":1,"c":1}'';
        };
      };
    # A file in `imports` is loaded as the module systems load it, at the top of the function and in its part of a
    # submodule, and as the part itself. It keeps its name, by which it counts once and `disabledModules` finds it. RED
    # where a file is refused in the module's place: the whole class, or the whole submodule, with it.
    test-a-file-among-the-imports-is-loaded =
      let
        T = lib.types;
        files = ../module-files;
        declared = {
          options.a = lib.mkOption {
            type = T.int;
            default = 0;
          };
          options.c = lib.mkOption {
            type = T.int;
            default = 0;
          };
          options.l = lib.mkOption {
            type = T.listOf T.int;
            default = [ ];
          };
        };
        see = c: "${toString (c.a or 0)}${toString (c.c or 0)}";
        list = c: builtins.toJSON (c.l or null);
        top =
          first: look:
          optionAt (modules: (lib.evalModules { modules = [ declared ] ++ first ++ modules; }).config) look;
        home = T.submoduleWith { modules = [ declared ]; };
        part =
          type: look: own: says:
          optionAt (readBy.nixpkgs type { }) (c: look (c.p.x or { })) { p.x = own; } { p.x = says; };
        both = names: {
          top = top [ ] see { a = 1; } { imports = names; };
          part = part (T.attrsOf home) see { a = 1; } { imports = names; };
        };
        one = name: { imports = [ name ]; };
      in
      {
        expr = {
          set = both [ (files + "/set.nix") ];
          text = both [ (toString (files + "/set.nix")) ];
          directory = both [ files ];
          # a function that wants `lib` and `config`, and a file that imports it
          function = both [ (files + "/function.nix") ];
          chain = both [ (files + "/chain.nix") ];
          twice = both [
            (files + "/set.nix")
            (files + "/set.nix")
          ];
          throws = both [ (files + "/throws.nix") ];
          # the guard lists it as well, or the target does: a list in it stands once
          guardToo = top [ ] list (one (files + "/list.nix")) (one (files + "/list.nix"));
          guardTooInPart = part (T.attrsOf home) list (one (files + "/list.nix")) (one (files + "/list.nix"));
          targetToo = top [ (files + "/list.nix") ] list { a = 1; } (one (files + "/list.nix"));
          # a list in the file: refused at that option, and nothing else with it
          onlyHere = top [ ] list { a = 1; } (one (files + "/list.nix"));
          besideList = top [ ] see { a = 1; } {
            imports = [
              (files + "/list.nix")
              (files + "/set.nix")
            ];
          };
          besideListInPart = part (T.attrsOf home) see { a = 1; } {
            imports = [
              (files + "/list.nix")
              (files + "/set.nix")
            ];
          };
          guardsList = top [ ] (c: see c + list c) {
            a = 1;
            l = [ 1 ];
          } (one (files + "/set.nix"));
          # a file that declares an option, from both sides: declared once
          declares = top [ ] (c: toString (c.fromFile or "none")) (one (files + "/declares.nix")) (
            one (files + "/declares.nix")
          );
          # a file that disables one the guard lists
          disables = top [ ] see {
            a = 1;
            imports = [ (files + "/set.nix") ];
          } (one (files + "/disables.nix"));
          disabled = top [ { disabledModules = [ (files + "/set.nix") ]; } ] see { a = 1; } (
            one (files + "/set.nix")
          );
          named = optionAt (modules: lib.evalModules { modules = [ declared ] ++ modules; }) (
            c: toString (map baseNameOf c.options.c.files)
          ) { a = 1; } (one (files + "/set.nix"));
          # the part itself
          itself = part (T.attrsOf home) see { a = 1; } (files + "/set.nix");
          itselfInSubmodule = part (T.attrsOf (T.submodule declared)) see { a = 1; } (
            files + "/function.nix"
          );
          itselfInNullOr = part (T.attrsOf (T.nullOr home)) see { a = 1; } (files + "/set.nix");
          # a set that can be called, which does not say what it takes
          functor = top [ ] see { a = 1; } {
            imports = [ { __functor = _: { config, ... }: { c = config.a; }; } ];
          };
          functionItself = part (T.attrsOf home) see { a = 1; } ({ config, ... }: { c = config.a; });
          inGen = optionAt (readBy.gen (T.attrsOf home) { }) (c: see (c.p.x or { })) { p.x.a = 1; } {
            p.x = one (files + "/chain.nix");
          };
        };
        expected =
          let
            loaded = c: {
              top = "1${toString c}";
              part = "1${toString c}";
            };
          in
          {
            set = loaded 1;
            text = loaded 1;
            directory = loaded 3;
            function = loaded 2;
            chain = loaded 2;
            twice = loaded 1;
            throws = {
              top = "refused";
              part = "refused";
            };
            guardToo = "[7]";
            guardTooInPart = "[7]";
            targetToo = "[7]";
            onlyHere = "refused";
            besideList = "11";
            besideListInPart = "11";
            guardsList = "11[1]";
            declares = "2";
            disables = "10";
            disabled = "10";
            named = "set.nix";
            itself = "11";
            itselfInSubmodule = "12";
            itselfInNullOr = "11";
            functor = "11";
            functionItself = "11";
            inGen = "12";
          };
      };
    # Within a submodule whose own answer is not believed, none is: an inner one without a function may have been written
    # with the outer one's `name`. RED where each is judged by its own modules, for a text is joined then.
    test-nothing-is-sure-within-a-submodule-that-is-not =
      let
        T = lib.types;
        hangs = name: if name == "x" then T.lines else T.str;
        inner =
          name:
          t.submodule {
            options.a = mkOption {
              type = hangs name;
              default = "";
            };
          };
        outer =
          f:
          t.attrsOf (
            t.submodule (
              { name, ... }:
              {
                options.s = mkOption {
                  type = f name;
                  default = { };
                };
              }
            )
          );
        at =
          type: k: put: own: says:
          optionAt (readBy.gen type { }) (c: builtins.toJSON (c.p.${k} or null)) { p.${k} = put own; } {
            p.${k} = put says;
          };
        s = a: { s = { inherit a; }; };
      in
      {
        expr = {
          two = at (outer inner) "x" s "b" "a";
          three = at (outer (
            name:
            t.submodule {
              options.i = mkOption {
                type = inner name;
                default = { };
              };
            }
          )) "x" (a: { s.i = { inherit a; }; }) "b" "a";
          either = at (outer (name: t.either t.int (inner name))) "x" s "b" "a";
          freeform = at (outer (name: T.submodule { freeformType = T.attrsOf (hangs name); })) "x" s "b" "a";
          # the price: the same text twice, and right without the function
          same = at (outer inner) "y" s "a" "a";
          beaten = at (outer inner) "y" s (mkForce "a") "b";
          # no function anywhere
          plain = optionAt (readBy.gen (t.submodule {
            options.s = mkOption {
              type = inner "y";
              default = { };
            };
          }) { }) (c: builtins.toJSON c.p) { p.s.a = "a"; } { p.s.a = "a"; };
        };
        expected = {
          two = "refused";
          three = "refused";
          either = "refused";
          freeform = "refused";
          same = "refused";
          beaten = ''{"s":{"a":"a"}}'';
          plain = ''{"s":{"a":"a"}}'';
        };
      };
    # The one answer to what a target declares stands among the target's own module options, where no configuration shows
    # it, and it waits for no definition. RED (`names`) where it is an option of the target's, (`forcedArgs`,
    # `argsBehindValue`) where it is a module argument.
    test-the-shared-declarations-do-not-show = {
      expr =
        let
          T = lib.types;
          p = {
            options.p.a = lib.mkOption {
              type = T.int;
              default = 0;
            };
            options.u = lib.mkOption {
              type = T.submodule {
                options.on = lib.mkOption {
                  type = T.bool;
                  default = false;
                };
              };
              default = { };
            };
          };
          at =
            first: look: own: says:
            optionAt (modules: (lib.evalModules { modules = first ++ modules; }).config) look own says;
        in
        {
          names = at [ p ] builtins.toJSON { } { u.on = true; };
          namesInGen = optionAt (
            modules:
            (evalModuleTree { } (
              [
                {
                  options.u = mkOption {
                    type = t.submodule {
                      options.on = mkOption {
                        type = t.bool;
                        default = false;
                      };
                    };
                    default = { };
                  };
                }
              ]
              ++ modules
            )).config
          ) builtins.toJSON { } { u.on = true; };
          forcedArgs = at [
            p
            { _module.args = lib.mkForce { z = 1; }; }
          ] (c: toString (c.u.on or "none")) { u.on = true; } { u.on = true; };
          argsBehindValue = at [
            p
            ({ config, ... }: { _module.args = lib.mkIf config.u.on { z = 1; }; })
          ] (c: toString (c.u.on or "none")) { u.on = true; } { u.on = true; };
        };
      expected = {
        names = ''{"p":{"a":0},"u":{"on":true}}'';
        namesInGen = ''{"u":{"on":true}}'';
        forcedArgs = "1";
        argsBehindValue = "1";
      };
    };
    # nixpkgs' own `nullOr` has a function for its merge from the start, and it is followed. RED where a merge that is a
    # function is refused.
    test-a-null-or-with-its-own-merge-is-followed = {
      expr =
        let
          at = optionAt (readBy.nixpkgs (lib.types.nullOr (lib.types.attrsOf lib.types.int)) null) isOne;
        in
        {
          beaten = at { p.a = lib.mkForce 1; } { p.a = 2; };
          same = at { p.a = 1; } { p.a = 1; };
        };
      expected = {
        beaten = "is one";
        same = "is one";
      };
    };
    # A default that throws, and an option only the function declares, take nothing from the value. RED where every value
    # is refused, and where the reader without the function is asked.
    test-a-value-is-served-without-asking-what-stands-without-it = {
      expr =
        let
          eval = first: modules: (lib.evalModules { modules = [ first ] ++ modules; }).config;
          int = default: lib.mkOption { type = lib.types.int; } // default;
        in
        {
          throwingDefault = optionAt (eval { options.p = int { default = throw "set me"; }; }) (
            c: toString (c.p or "none")
          ) { } { p = 1; };
          ownOption =
            optionAt (eval { options.q = int { default = 0; }; }) (c: toString (c.q or "none"))
              {
                p = 1;
                q = 1;
              }
              {
                options.p = int { };
                config.q = 1;
              };
        };
      expected = {
        throwingDefault = "1";
        ownOption = "1";
      };
    };
    # Where a type takes equal definitions alone, the place of the function's says nothing: the value is handed on and the
    # type judges it. RED where every value is refused.
    test-a-value-whose-place-says-nothing-is-handed-on =
      let
        T = lib.types;
        see = c: builtins.toJSON c.p;
        say = v: w: if builtins.isAttrs v && v ? p then w else { p = w; };
        at =
          read: type: default: v:
          optionAt (read type default) see (say v v) (say v v);
        np = at readBy.nixpkgs;
        gen = at readBy.gen;
        user = T.submodule {
          options.shell = lib.mkOption {
            type = T.str;
            default = "sh";
          };
        };
      in
      {
        expr = {
          same = {
            bool = np T.bool false true;
            port = np T.port 1 22;
            float = np T.float 0.5 1.5;
            line = np T.singleLineStr "" "a";
            matching = np (T.strMatching "[ab]") "b" "a";
            enum = np (T.enum [
              "a"
              "b"
            ]) "b" "a";
            path = np T.path "/a" "/b";
            nothing = np (T.nullOr (T.listOf T.int)) [ 1 ] null;
            oneOf = np (T.oneOf [
              T.int
              T.bool
              T.str
            ]) 0 "a";
            between = np (T.numbers.between 0 9) 0 1;
            coerced = np (T.coercedTo T.int toString T.str) "" 1;
            entry = np (T.attrsOf user) { } { ann.shell = "zsh"; };
            settings = np T.json { } { s.k = 1; };
            genBool = gen t.bool false true;
            genEntry = gen (t.attrsOf t.str) { } { a = "x"; };
          };
          # an option without a default, which only the function sets
          noDefault = optionAt (
            modules:
            (lib.evalModules { modules = [ { options.p = lib.mkOption { type = T.int; }; } ] ++ modules; })
            .config
          ) see { } { p = 1; };
          # another value is a conflict, which the type names
          other = optionAt (readBy.nixpkgs T.int 0) see { p = 1; } { p = 2; };
          # beside it a list, whose place counts
          partly =
            map
              (
                look:
                optionAt (readBy.nixpkgs T.json { }) look { } {
                  p.a = 1;
                  p.b = [ 1 ];
                }
              )
              [
                (c: toString (c.p.a or "none"))
                (c: toString (c.p.b or "none"))
              ];
          joined = np T.lines "" "a";
        };
        expected = {
          same = {
            bool = "true";
            port = "22";
            float = "1.5";
            line = ''"a"'';
            matching = ''"a"'';
            enum = ''"a"'';
            path = ''"/b"'';
            nothing = "null";
            oneOf = ''"a"'';
            between = "1";
            coerced = ''"1"'';
            entry = ''{"ann":{"shell":"zsh"}}'';
            settings = ''{"s":{"k":1}}'';
            genBool = "true";
            genEntry = ''{"a":"x"}'';
          };
          noDefault = "1";
          other = "refused";
          partly = [
            "1"
            "refused"
          ];
          joined = "refused";
        };
      };
    # A name no option declares is taken by the submodule's `freeformType`. RED where such a name is not followed.
    test-a-name-a-freeform-type-takes-is-followed = {
      expr =
        let
          open = lib.types.submodule { freeformType = lib.types.attrsOf lib.types.int; };
          genOpen = t.submodule { freeformType = t.attrsOf t.int; };
          np = optionAt (readBy.nixpkgs open { }) isOne;
          gen = optionAt (readBy.gen genOpen { }) isOne;
        in
        {
          beaten = np { p.a = lib.mkForce 1; } { p.a = 2; };
          same = np { p.a = 1; } { p.a = 1; };
          beats = np { p.a = 2; } { p.a = lib.mkForce 1; };
          other = np { p.a = 1; } { p.a = 2; };
          entry = optionAt (readBy.nixpkgs (lib.types.attrsOf open) { }) (c: toString (c.p.k.a or "none")) {
            p.k.a = lib.mkForce 1;
          } { p.k.a = 2; };
          json = optionAt (readBy.nixpkgs (lib.types.submodule { freeformType = lib.types.json; }) { }) (
            c: toString (c.p.a.b or "none")
          ) { p.a.b = lib.mkForce 1; } { p.a.b = 2; };
          beatenInGen = gen { p.a = mkForce 1; } { p.a = 2; };
          sameInGen = gen { p.a = 1; } { p.a = 1; };
          # TODAY'S BEHAVIOUR: at the top of the reader the freeform type is not known in time
          top = optionAt (
            modules:
            (lib.evalModules { modules = [ { freeformType = lib.types.attrsOf lib.types.int; } ] ++ modules; })
            .config
          ) (c: toString (c.p or "none")) { p = lib.mkForce 1; } { p = 2; };
        };
      expected = {
        beaten = "is one";
        same = "is one";
        beats = "is one";
        other = "refused";
        entry = "1";
        json = "1";
        beatenInGen = "is one";
        sameInGen = "is one";
        top = "refused";
      };
    };
    # nixpkgs keeps the first of two equal texts, and with it its context: which it is hangs on the place. gen-merge keeps
    # both contexts. RED where a text is handed on without asking what stands first.
    test-an-equal-text-with-another-context-is-refused =
      let
        T = lib.types;
        inStore = builtins.appendContext "x" {
          "/nix/store/00000000000000000000000000000000-x".path = true;
        };
        see = v: "${builtins.unsafeDiscardStringContext v}${if builtins.hasContext v then "+" else ""}";
        at =
          read: type: default: put: get: own: says:
          optionAt (read type default) (c: builtins.unsafeDiscardStringContext (see (get c))) (put own) (
            put says
          );
        top = at readBy.nixpkgs T.str "" (p: { inherit p; }) (c: c.p);
        entry = at readBy.nixpkgs (T.attrsOf (
          T.submodule {
            options.a = lib.mkOption { type = T.str; };
          }
        )) { } (v: { p.k.a = v; }) (c: c.p.k.a or "");
        text = at readBy.nixpkgs (T.attrsOf T.str) { } (v: { p.a = v; }) (c: c.p.a or "");
        gen = at readBy.gen t.str "" (p: { inherit p; }) (c: c.p);
        four = f: {
          same = f inStore inStore;
          functionOnly = f "x" inStore;
          guardOnly = f inStore "x";
          neither = f "x" "x";
        };
      in
      {
        expr = {
          top = four top;
          # only the function sets it
          alone = optionAt (readBy.nixpkgs T.str "") (c: builtins.unsafeDiscardStringContext (see c.p)) { } {
            p = inStore;
          };
          entry = four entry;
          # below `attrsOf` alone the other definitions are not seen: a context refuses, and without one the function's
          # stands last, so the value is what stands without it
          text = four text;
          gen = four gen;
        };
        expected = {
          alone = "x+";
          top = {
            same = "x+";
            functionOnly = "refused";
            guardOnly = "refused";
            neither = "x";
          };
          entry = {
            same = "x+";
            functionOnly = "refused";
            guardOnly = "refused";
            neither = "x";
          };
          text = {
            same = "refused";
            functionOnly = "refused";
            guardOnly = "x+";
            neither = "x";
          };
          gen = {
            same = "x+";
            functionOnly = "x+";
            guardOnly = "x+";
            neither = "x";
          };
        };
      };
    # What is handed on is what the function says to this reader (den-hoag-m4ows is the fault this must not widen). RED
    # where one reader's value serves another.
    test-a-value-handed-on-is-its-own-readers =
      let
        beside = coord: [
          (guard (pred.has "host") { nixos.q = 1; })
          (naming coord)
        ];
      in
      {
        expr = {
          host = fleet (beside "host");
          user = fleet (beside "user");
        };
        expected = {
          host = {
            igloo = "igloo";
            iceberg = "iceberg";
          }
          // hostOf;
          # a host is handed both its users' values, which conflict
          user = {
            igloo = "refused";
            iceberg = "refused";
            ann = "ann";
            bob = "bob";
            cyd = "cyd";
            dan = "dan";
          };
        };
      };
    # A file, or a module with a `key`, that both sides import counts once, and the module system keeps the copy it reaches
    # first. RED where that is the function's though the guard reaches it through a few files more: a list in it is refused.
    test-what-both-sides-import-is-the-guards =
      let
        T = lib.types;
        file = ../module-files/list.nix;
        keyed = {
          key = "both";
          l = [ 7 ];
        };
        list = {
          options.l = lib.mkOption {
            type = T.listOf T.int;
            default = [ ];
          };
        };
        # `m` behind `k` modules that import one another
        behind = k: m: builtins.foldl' (x: _: { imports = [ x ]; }) m (builtins.genList (i: i) k);
        see = c: builtins.toJSON (c.l or null);
        top = optionAt (modules: (lib.evalModules { modules = [ list ] ++ modules; }).config) see;
        gen = optionAt (
          modules:
          (evalModuleTree { } (
            [
              {
                options.l = mkOption {
                  type = t.listOf t.int;
                  default = [ ];
                };
              }
            ]
            ++ modules
          )).config
        ) see;
        part =
          own: says:
          optionAt (readBy.nixpkgs (T.attrsOf (T.submoduleWith { modules = [ list ]; })) { }) (
            c: see (c.p.x or { })
          ) { p.x = own; } { p.x = says; };
        one = m: { imports = [ m ]; };
        both = m: {
          top = top (behind 6 (one m)) (one m);
          gen = gen (behind 6 (one m)) (one m);
          part = part (behind 6 (one m)) (one m);
        };
        all = {
          top = "[7]";
          gen = "[7]";
          part = "[7]";
        };
      in
      {
        expr = {
          file = both file;
          key = both keyed;
          inFunction = top (behind 6 (one file)) (one (_: one file));
          itself = part (behind 5 (one file)) file;
          # TODAY'S LIMIT: the function's own copy stands eight levels deeper and no more
          farther = top (behind 12 (one file)) (one file);
        };
        expected = {
          file = all;
          key = all;
          inFunction = "[7]";
          itself = "[7]";
          farther = "refused";
        };
      };
    # A priority round a whole module, or round a set of options, stands at each value in it. RED where the refusal's own
    # priority stands below it as a second one: the option's type is handed a wrapper, and its message names no function.
    test-a-priority-round-a-module-stands-at-its-values =
      let
        T = lib.types;
        declared = make: type: {
          options.a = make {
            type = type.int;
            default = 0;
          };
          options.l = make {
            type = type.listOf type.int;
            default = [ ];
          };
          options.n.b = make {
            type = type.int;
            default = 0;
          };
        };
        see = c: "${toString c.a}${toString c.n.b}";
        list = c: builtins.toJSON c.l;
        nixpkgs = optionAt (
          modules: (lib.evalModules { modules = [ (declared lib.mkOption T) ] ++ modules; }).config
        );
        gen = optionAt (modules: (evalModuleTree { } ([ (declared mkOption t) ] ++ modules)).config);
        both = own: says: {
          nixpkgs = nixpkgs see own says;
          gen = gen see own says;
        };
        same = v: {
          nixpkgs = v;
          gen = v;
        };
        inherit (lib) mkDefault;
        one = type: optionAt (readBy.nixpkgs type { }) (c: builtins.toJSON c.p);
      in
      {
        expr = {
          config = both { a = 1; } { config = mkForce { n.b = 2; }; };
          item = both { a = 1; } { imports = [ (mkForce { n.b = 2; }) ]; };
          whole = both { a = 1; } (mkForce {
            n.b = 2;
          });
          beats = both { a = 1; } { config = mkForce { a = 2; }; };
          beaten = both { a = 1; } {
            config = mkDefault {
              a = 2;
              n.b = 2;
            };
          };
          equal = both { a = mkForce 1; } { config = mkForce { a = 1; }; };
          merged = both { a = 1; } {
            imports = [
              (mkForce (mkMerge [
                { a = 2; }
                { n.b = 2; }
              ]))
            ];
          };
          options = both { a = 1; } { n = mkForce { b = 2; }; };
          equalOptions = both { n = mkForce { b = 2; }; } { n = mkForce { b = 2; }; };
          # a list in it is refused, by the function's name, and nothing else with it
          list = nixpkgs list { a = 1; } {
            config = mkForce {
              l = [ 1 ];
              a = 2;
            };
          };
          besideList = nixpkgs see { a = 1; } {
            config = mkForce {
              l = [ 1 ];
              a = 2;
            };
          };
          listBeaten = nixpkgs list { l = [ 3 ]; } { config = mkDefault { l = [ 1 ]; }; };
          # an option that takes any set would be handed the refusal's wrapper as its value
          json = one T.json { p = 1; } { config = mkForce { p = 1; }; };
          jsonNames = one (T.attrsOf T.json) { p.k = 1; } { imports = [ (mkForce { p.k = 1; }) ]; };
          anything = one T.anything { p = "t"; } (mkForce {
            p = "t";
          });
          ordered = nixpkgs see { a = mkForce 2; } { a = mkForce (lib.mkAfter 2); };
          # round a submodule's part: a second property stands round its names
          entry =
            optionAt
              (readBy.nixpkgs (T.attrsOf (T.submoduleWith { modules = [ (declared lib.mkOption T) ]; })) { })
              (
                c:
                see (
                  c.p.x or {
                    a = 0;
                    n.b = 0;
                  }
                )
              )
              { p.x.a = mkForce 1; }
              {
                p.x = mkForce (
                  mkIf true {
                    a = 1;
                    n.b = 2;
                  }
                );
              };
          entryInNullOr =
            optionAt (readBy.nixpkgs (T.attrsOf (T.nullOr (T.submodule (declared lib.mkOption T)))) { })
              (
                c:
                see (
                  c.p.x or {
                    a = 0;
                    n.b = 0;
                  }
                )
              )
              { p.x.a = mkForce 1; }
              {
                p.x = mkForce (mkMerge [
                  { a = 1; }
                  { n.b = 2; }
                ]);
              };
          # the module system itself refuses `a` here; the rest stays readable
          besideIf = nixpkgs list { a = 1; } { config = mkForce (mkIf true { a = 2; }); };
        };
        expected = {
          config = same "12";
          item = same "12";
          whole = same "12";
          beats = same "20";
          beaten = same "12";
          equal = same "10";
          merged = same "22";
          options = same "12";
          equalOptions = same "02";
          list = "refused";
          besideList = "20";
          listBeaten = "[3]";
          json = "1";
          jsonNames = ''{"k":1}'';
          anything = ''"t"'';
          ordered = "20";
          entry = "12";
          entryInNullOr = "12";
          besideIf = "[]";
        };
      };
    # The function may ask for whatever the target hands a module, `specialArgs` and `_module.args` alike: `modulesPath` as
    # NixOS gives it. RED where the arguments of the target do not reach the function that stands in the slot.
    test-the-targets-arguments-reach-the-function =
      let
        T = lib.types;
        file = ../module-files;
        at =
          args: says:
          gotWith
            {
              evaluate =
                modules:
                (lib.evalModules {
                  specialArgs.modulesPath = toString file;
                  modules = [
                    {
                      options.a = lib.mkOption {
                        type = T.int;
                        default = 0;
                      };
                      options.c = lib.mkOption {
                        type = T.int;
                        default = 0;
                      };
                      config._module.args.utils.two = 2;
                    }
                  ]
                  ++ modules;
                }).config;
              look = c: "${toString c.a}${toString c.c}";
            }
            (main [
              (guard (pred.has "host") { nixos.a = 1; })
              (fnWith { inherit args says; } (mkForce [ ]))
            ]);
        first = v: builtins.head (lib.splitString " / " v);
      in
      {
        expr = builtins.mapAttrs (_: first) {
          modulesPath = at { modulesPath = false; } (
            { modulesPath, ... }: { imports = [ (modulesPath + "/set.nix") ]; }
          );
          utils = at { utils = false; } ({ utils, ... }: { c = utils.two; });
          config = at { config = false; } ({ config, ... }: { c = config.a; });
        };
        expected = {
          modulesPath = "11";
          utils = "12";
          config = "11";
        };
      };
    # A relation made by hand need not say what it supplies; then nothing is ruled out.
    test-an-unknown-supply-refuses = {
      expr = gotWith { relation = r: removeAttrs r [ "supplies" ]; } (main [
        own
        (fnWith { coord = "user"; } force)
      ]);
      expected = "refused / m";
    };
    # A copy of the list alone brings no slot: what its source had outranked stays out, what it had not is delivered.
    test-a-copied-list-keeps-what-its-source-outranked-out = {
      expr = {
        outranked = copy (o: { inherit (o) includes; }) force;
        kept = copy (o: { inherit (o) includes; }) [ "a" ];
        both = copy (o: { inherit (o) nixos includes; }) force;
      };
      expected = {
        outranked = "a / ";
        kept = "a h / ";
        both = "h a / ";
      };
    };
    # A copy of both, handed over as a loader does (`brought`: the definition). Another definition's priority on `includes`
    # drops the copied list, and the function speaks as one written here. RED before: `a / ` and `a o / m`, silently.
    test-a-copy-with-its-slot-outlives-the-list-it-came-in = {
      expr =
        let
          with' = saying (fn [ ]);
          saying =
            other: defs: more:
            gotWith { } (
              [
                { aspects.other = other; }
                ({ config, ... }: { aspects.main = handed { inherit (config.aspects.other) nixos includes; }; })
              ]
              ++ main (defs ++ more)
            );
          handed =
            d:
            d
            // {
              loom.handed = [
                {
                  nodes = [
                    {
                      brought = d;
                      at = "main";
                    }
                  ];
                  inherit (d) includes;
                }
              ];
            };
          listed = handed { includes = force; };
        in
        {
          alone = with' [ listed ] [ ];
          # copied inside a guard's body, where nobody hands it over
          inABody = gotWith { } (
            [
              { aspects.other = fn [ ]; }
              (
                { config, ... }:
                {
                  aspects.main = guard (pred.has "host") {
                    inherit (config.aspects.other) nixos includes;
                    home = mark "m";
                  };
                }
              )
            ]
            ++ main [ { includes = force; } ]
          );
          besideAGuard = with' [ listed ] [ own ];
          # what a function written here may say without being refused, a copied one may too
          emptyList = saying (fnWith { says = _: { marks = [ ]; }; } [ ]) [ listed ] [ own ];
          off = saying (fnWith { says = _: mkIf false (mark "h"); } [ ]) [ listed ] [ own ];
          outranked =
            saying (fn [ ])
              [ listed ]
              [
                own
                { nixos.marks = mkForce [ "x" ]; }
              ];
          classForce =
            with'
              [ listed ]
              [
                own
                { nixos = mkForce (mark "x"); }
              ];
        };
      expected = {
        alone = "h a / ";
        inABody = "refused / m";
        besideAGuard = "refused / m";
        emptyList = "a o / m";
        off = "a o / m";
        outranked = "x / m";
        classForce = "a x / m";
      };
    };
    # A class value copied without its function: the list was not copied, or went elsewhere, or the value stands at another
    # class. The slot is known, so the function is found and what it says here is refused by name, in that class only.
    # RED before: `a o / m` and the like in the first six, without a message.
    test-a-slot-nothing-fills-is-refused = {
      expr =
        let
          run =
            other: f:
            gotWith { } (
              [
                { aspects.other = other; }
                ({ config, ... }: { aspects.main = f config.aspects.other; })
              ]
              ++ main [ own ]
            );
          said = fn [ ];
          value = o: { inherit (o) nixos; };
          list = o: { inherit (o) includes; };
          G = guard (pred.has "host");
        in
        {
          alone = run said value;
          outranked = run (fn force) value;
          listInABody = gotWith { } (
            [
              { aspects.other = fn force; }
              ({ config, ... }: { aspects.main = value config.aspects.other; })
              ({ config, ... }: { aspects.main = G (list config.aspects.other); })
            ]
            ++ main [ own ]
          );
          listInAPart = run (fn force) (
            o:
            G {
              inherit (o) nixos;
              includes = [ (list o) ];
            }
          );
          otherClass = run said (o: {
            home = o.nixos;
          });
          otherClassInABody = run (fn force) (o: G ({ home = o.nixos; } // list o));
          underAProperty = run said (o: G { nixos = mkForce o.nixos; });
          # nothing is missing: the function says nothing here, or another element of the host brings it
          saysNothing = run (fnWith { says = _: { marks = [ ]; }; } [ ]) value;
          inAMerge = run said (
            o:
            G {
              nixos = mkMerge [
                o.nixos
                (mark "p")
              ];
            }
          );
          noReader = run (fnWith { coord = "user"; } [ ]) value;
          classForced = run said (o: {
            nixos = mkForce (mark "x");
          });
          listedToo = gotWith { } [
            { aspects.other = said; }
            (
              { config, ... }:
              {
                aspects.main = value config.aspects.other // {
                  includes = [
                    "other"
                    (G { home = mark "m"; })
                  ];
                };
              }
            )
          ];
          # an aspect nobody lists may throw: it is not the one
          besideAThrow = gotWith { } (
            [
              { aspects.other = fnWith { says = _: { }; } [ ]; }
              { aspects.bad = throw "bad"; }
              ({ config, ... }: { aspects.main = value config.aspects.other; })
            ]
            ++ main [ own ]
          );
        };
      expected = {
        alone = "refused / m";
        outranked = "refused / m";
        listInABody = "refused / m";
        listInAPart = "refused / m";
        otherClass = "o / refused";
        otherClassInABody = "a o / refused";
        saysNothing = "o / m";
        inAMerge = "refused / m";
        noReader = "o / m";
        classForced = "x / m";
        underAProperty = "refused / m";
        listedToo = "h / m";
        besideAThrow = "o / m";
      };
    };
    # A merge at the class key that holds an override is refused by the module system that reads it. Read as a
    # module, the override would drop `a` without a message.
    test-a-merge-with-an-override-stays-one = {
      expr = gotWith { } [
        { aspects.other = fn [ ]; }
        (
          { config, ... }:
          {
            aspects.main = guard (pred.has "host") {
              nixos = mkMerge [
                config.aspects.other.nixos
                (mkForce (mark "p"))
              ];
              includes = [ "a" ];
            };
          }
        )
      ];
      expected = "refused / ";
    };
    # CONTROL: where nothing outranks the function the reader is refused, as it always was.
    test-a-function-nothing-outranks-is-delivered = {
      expr = {
        alone = got [ (fn [ ]) ];
        inPart = got [ (part (fn [ "a" ])) ];
        forceOff = got [
          (fn [ "a" ])
          { includes = mkIf false force; }
        ];
      };
      expected = {
        alone = "h o / m";
        forceOff = "a h o / m";
        inPart = "a h o / m";
      };
    };
  };
}
