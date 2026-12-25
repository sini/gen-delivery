# ONE FORM WHETHER OR NOT IT JOINS: another node's declaration never changes what this node receives.
#
# gen-aspects classes a named value fleet-wide: an applied sighting (a named value in a guard's body)
# JOINS a static class when some node declares that value statically. The id follows the join (the
# ruled rule). The delivered content must not: a static class's value is the aspect type's merged
# form, one `imports` deeper than the applied element, and the module system orders definitions by
# that depth, so handing over the class's value let an unrelated node's `includes` reorder this
# node's list options. It also handed over the class's member, not this node's own element, so where
# the class holds two `==`-equal members this node's own content was dropped for the other node's.
#
# Every arm differs from its base in ONE thing: iceberg's `includes`. igloo's answer is read through
# nixpkgs' module system and gen-merge's, so the cell holds for the evaluator NixOS uses.
# The repair (den-hoag-3i3et Part A): every item records where its value is written (`writtenAt`) and
# is read there; the class's node gives only the id. A value written plainly keeps the merged form,
# one in a guard the raw form, one written both ways the plain one.
# RED at gen-delivery 4fccde5: ORDER reads `v a igloo g` against the base's `a igloo v g` (and the
# nested arm `vn-inner vn a igloo g`); CONTENT reads `float:1.0` for `int:1`; number form and context
# take iceberg's copy in every form; the guard inside a guarded value stops answering; the eight
# equal hosts split between `int:1` and `float:1.0`.
{
  genDeliveryWith,
  scope,
  aspects,
  genMerge,
  nixpkgs,
  prelude,
  term,
  ...
}:
let
  inherit (aspects) guard pred;
  inherit (nixpkgs) lib;
  t = genMerge.types;
  # `ref` answers a door body (what a context function is lowered to): an unnamed element that holds a named value
  cnf = {
    keySemantics.nixos.category = "class";
    ref = _: {
      right = {
        output = {
          nixos.marks = [ "g" ];
          includes = [
            {
              nixos.marks = [ "u" ];
              includes = [ v ];
            }
            "a"
          ];
        };
        scope = { };
      };
    };
  };
  ev =
    mods:
    (genMerge.evalModuleTree { } (
      [
        ((aspects.mkAspectSchema cnf).mkAspectModule { })
        {
          options.hosts = genMerge.mkOption {
            type = t.attrsOf t.raw;
            default = { };
          };
        }
      ]
      ++ mods
    )).config;
  src = n: "entity:${builtins.hashString "sha256" n}";
  project =
    values:
    (genDeliveryWith scope).project {
      instances =
        aspects.instancesFor cnf values.aspects
          {
            suppliers = builtins.listToAttrs (
              map (h: {
                name = src h;
                value.host.name = h;
              }) (builtins.attrNames values.hosts)
            );
            containment = { };
          }
          (
            builtins.mapAttrs (h: v: {
              members = v.aspects;
              sources.host = src h;
            }) values.hosts
          );
      selectNodes = _: values.hosts;
    } cnf values;
  hosts = {
    igloo.aspects = [ "igloo" ];
    iceberg.aspects = [ "iceberg" ];
  };
  isIgloo = pred.eq [
    "host"
    "name"
  ] "igloo";
  # A node's delivered modules, evaluated against list options by both module systems. `ns` renders
  # each value with its type, so `1` and `1.0` differ; `ctx` is each `s` string's context.
  readAt =
    hosts': h: as:
    let
      p = project (ev [
        {
          aspects = as;
          hosts = hosts';
        }
      ]);
      mods = p.nodes.${h}.classes.nixos;
      np = lib.evalModules {
        modules = [
          {
            options.marks = lib.mkOption {
              type = lib.types.listOf lib.types.str;
              default = [ ];
            };
            options.ns = lib.mkOption {
              type = lib.types.listOf lib.types.raw;
              default = [ ];
            };
            options.s = lib.mkOption {
              type = lib.types.listOf lib.types.str;
              default = [ ];
            };
          }
        ]
        ++ mods;
      };
      gm = genMerge.evalModuleTree { } (
        [
          {
            options.marks = genMerge.mkOption {
              type = t.listOf t.str;
              default = [ ];
            };
          }
          {
            options.ns = genMerge.mkOption {
              type = t.listOf t.raw;
              default = [ ];
            };
          }
          {
            options.s = genMerge.mkOption {
              type = t.listOf t.str;
              default = [ ];
            };
          }
        ]
        ++ mods
      );
    in
    {
      marks = np.config.marks;
      genMergeMarks = gm.config.marks;
      ns = map (x: "${builtins.typeOf x}:${builtins.toJSON x}") np.config.ns;
      ctx = map builtins.hasContext np.config.s;
      ids = p.nodes.${h}.elementIds.nixos;
      icebergIds = p.nodes.iceberg.elementIds.nixos or [ ];
    };
  read = readAt hosts "igloo";
  # igloo with iceberg absent: THE ORACLE every arm is held to.
  alone = as: readAt { igloo.aspects = [ "igloo" ]; } "igloo" (as // { iceberg = { }; });
  # what an arm owes: igloo in the fleet equals igloo alone, in marks, values, context and ids'
  # count (the joined id itself follows the ruled join)
  sameAsAlone =
    as:
    let
      f = read as;
      a = alone as;
    in
    f.marks == a.marks && f.genMergeMarks == a.genMergeMarks && f.ns == a.ns && f.ctx == a.ctx;

  v = {
    name = "v";
    nixos.marks = [ "v" ];
  };
  vn = {
    name = "vn";
    nixos.marks = [ "vn" ];
    includes = [ { nixos.marks = [ "vn-inner" ]; } ];
  };
  # igloo holds `x` inside its guard and reaches `a` after it; iceberg is the only thing that varies.
  order = x: icebergIncludes: {
    a.nixos.marks = [ "a" ];
    igloo = {
      nixos.marks = [ "igloo" ];
      includes = [
        (guard isIgloo {
          nixos.marks = [ "g" ];
          includes = [ x ];
        })
        "a"
      ];
    };
    iceberg.includes = icebergIncludes;
  };
  # igloo also writes `v` plainly, so it receives the merged form it wrote there (a value written
  # both ways is read at the plain declaration).
  both = icebergIncludes: {
    a.nixos.marks = [ "a" ];
    igloo = {
      nixos.marks = [ "igloo" ];
      includes = [
        (guard isIgloo {
          nixos.marks = [ "g" ];
          includes = [ v ];
        })
        "a"
        v
      ];
    };
    iceberg.includes = icebergIncludes;
  };
  w = n: {
    name = "w";
    nixos.marks = [ "w" ];
    nixos.ns = [ n ];
  };
  content = icebergIncludes: {
    igloo.includes = [ (guard isIgloo { includes = [ (w 1) ]; }) ];
    iceberg.includes = icebergIncludes;
  };

  # A value igloo writes plainly, in its guard, or both; iceberg writes the `==`-equal other spelling.
  spelled = form: x: other: {
    igloo.includes =
      (if form == "guard" then [ ] else [ x ])
      ++ (if form == "plain" then [ ] else [ (guard isIgloo { includes = [ x ]; }) ]);
    iceberg.includes = [ other ];
  };
  drv = derivation {
    name = "one-form-ctx";
    builder = "/bin/sh";
    system = "x86_64-linux";
  };
  withCtx = "${drv}";
  noCtx = builtins.unsafeDiscardStringContext withCtx;
  sv = str: {
    name = "sv";
    nixos.marks = [ "sv" ];
    nixos.s = [ str ];
  };
  forms = [
    "plain"
    "guard"
    "both"
  ];
  # igloo `w 1.0` against iceberg `w 1`; igloo's context-carrying string against iceberg's copy
  # without it.
  numberArms = map (f: spelled f (w 1.0) (w 1)) forms;
  contextArms = map (f: spelled f (sv withCtx) (sv noCtx)) forms;

  # A named value whose own include is a guard declared as an aspect and included by key.
  vG = {
    name = "vG";
    nixos.marks = [ "vG" ];
    includes = [ "gg" ];
  };
  guardHoldsGuard = icebergIncludes: {
    a.nixos.marks = [ "a" ];
    gg = guard isIgloo { nixos.marks = [ "gg" ]; };
    igloo = {
      nixos.marks = [ "igloo" ];
      includes = [
        (guard isIgloo {
          nixos.marks = [ "g" ];
          includes = [ vG ];
        })
        "a"
      ];
    };
    iceberg.includes = icebergIncludes;
  };

  # EIGHT EQUAL HOSTS: each includes the same two shared guards, one holding `w 1`, the other
  # `w 1.0`. A host's own two spellings are one class; which it keeps must not follow its name.
  eight = builtins.genList (i: "h${toString i}") 8;
  eightHosts = builtins.listToAttrs (
    map (h: {
      name = h;
      value.aspects = [
        "gi"
        "gf"
      ];
    }) eight
  );
  eightAspects = {
    gi = guard (pred.has "host") { includes = [ (w 1) ]; };
    gf = guard (pred.has "host") { includes = [ (w 1.0) ]; };
  };
  eightAnswers = map (h: (readAt eightHosts h eightAspects).ns) eight;

  # AN UNRELATED INCLUDE WRITTEN FIRST: igloo alone writes `k` unrelated values, then two guards
  # holding `w 1` and `w 1.0`. The guards' include positions are `k` and `k + 1`; compared as text,
  # `10` sorts before `9`, so the copy read first would depend on how many unrelated includes
  # precede them. Compared as numbers, the first written copy wins for every `k`.
  tenthCounts = [
    0
    7
    9
    10
    99
  ];
  tenthAspects = k: {
    igloo = {
      nixos.marks = [ "igloo" ];
      includes = builtins.genList (i: { nixos.marks = [ "u${toString i}" ]; }) k ++ [
        (guard isIgloo {
          nixos.marks = [ "g1" ];
          includes = [ (w 1) ];
        })
        (guard isIgloo {
          nixos.marks = [ "g2" ];
          includes = [ (w 1.0) ];
        })
      ];
    };
  };
  tenthAt = k: alone (tenthAspects k);

  # A MIXED reach: igloo writes one named value plainly and, spelled the other way, in its guard.
  # Its table holds the static declaration and the instance vertex; the static copy is read first.
  mixed = plain: guarded: {
    igloo.includes = [
      plain
      (guard isIgloo { includes = [ guarded ]; })
    ];
  };

  # A STATIC FLEET on the shared path: three hosts, each a member of `a`, `b` and `c`, `c` including
  # `a`; `a` and `b` write one named value plainly, `b` also unnamed content. No guard anywhere, so
  # every reach is a static one, built by the static table.
  staticHosts = builtins.listToAttrs (
    map
      (h: {
        name = h;
        value.aspects = [
          "a"
          "b"
          "c"
        ];
      })
      [
        "s0"
        "s1"
        "s2"
      ]
  );
  staticAspects = {
    a = {
      nixos.marks = [ "a" ];
      includes = [ v ];
    };
    b = {
      nixos.marks = [ "b" ];
      includes = [
        v
        { nixos.marks = [ "b-inner" ]; }
      ];
    };
    c = {
      nixos.marks = [ "c" ];
      includes = [ "a" ];
    };
  };
  staticRead =
    h:
    let
      r = readAt staticHosts h staticAspects;
    in
    {
      inherit (r) marks genMergeMarks;
      ids = builtins.length r.ids;
    };
  # the order every `k` owes: the guards' marks and the one `w`, after the k unrelated values
  tenthOrder = k: builtins.filter (m: builtins.match "u[0-9]+" m == null) (tenthAt k).marks;
  tenthUnrelated = k: builtins.filter (m: builtins.match "u[0-9]+" m != null) (tenthAt k).marks;

  orderBase = read (order v [ ]);
  orderJoined = read (order v [ v ]);
  nestedBase = read (order vn [ ]);
  nestedJoined = read (order vn [ vn ]);
  # control: iceberg's includes change to a value igloo never holds
  orderOther = read (
    order v [
      {
        name = "u";
        nixos.marks = [ "u" ];
      }
    ]
  );
  bothBase = read (both [ ]);
  bothJoined = read (both [ v ]);
  contentBase = read (content [ ]);
  contentJoinedA = read (content [
    (w 1.0)
    (w 1)
  ]);
  contentJoinedB = read (content [
    (w 1)
    (w 1.0)
  ]);
  last = l: builtins.elemAt l (builtins.length l - 1);
in
{
  # ORDER. igloo's list option is the same whether or not iceberg declares the value igloo's guard
  # holds, through both module systems, for the value and for content nested under it. The
  # controls: iceberg declaring an unrelated value, and igloo reaching `v` statically itself, where
  # igloo receives the merged form it wrote plainly either way.
  flake.tests.one-form-whether-joined.test-order-is-independent-of-another-node = {
    expr = {
      joined = orderJoined.marks;
      joinedGenMerge = orderJoined.genMergeMarks;
      nested = nestedJoined.marks;
      other = orderOther.marks;
      both = bothJoined.marks;
      sameAsBase = [
        (orderJoined.marks == orderBase.marks)
        (orderJoined.genMergeMarks == orderBase.genMergeMarks)
        (nestedJoined.marks == nestedBase.marks)
        (bothJoined.marks == bothBase.marks)
      ];
    };
    expected = {
      joined = [
        "v"
        "a"
        "g"
        "igloo"
      ];
      joinedGenMerge = [
        "v"
        "a"
        "g"
        "igloo"
      ];
      nested = [
        "vn-inner"
        "vn"
        "a"
        "g"
        "igloo"
      ];
      other = [
        "v"
        "a"
        "g"
        "igloo"
      ];
      both = [
        "v"
        "a"
        "g"
        "igloo"
      ];
      sameAsBase = [
        true
        true
        true
        true
      ];
    };
  };

  # NUMBER FORM AND STORE DEPENDENCY, written plainly, in igloo's guard, or both: igloo receives
  # what it wrote, the float `1.0` and its context, never iceberg's `==`-equal copy.
  flake.tests.one-form-whether-joined.test-own-spelling-and-context-in-every-form = {
    expr = {
      numberSameAsAlone = map sameAsAlone numberArms;
      number = map (as: (read as).ns) numberArms;
      contextSameAsAlone = map sameAsAlone contextArms;
      context = map (as: (read as).ctx) contextArms;
    };
    expected = {
      numberSameAsAlone = [
        true
        true
        true
      ];
      number = [
        [ "float:1.0" ]
        [ "float:1.0" ]
        [ "float:1.0" ]
      ];
      contextSameAsAlone = [
        true
        true
        true
      ];
      context = [
        [ true ]
        [ true ]
        [ true ]
      ];
    };
  };

  # WHERE A NAMED VALUE IN A GUARD'S BODY STANDS: where it is written, as the same value without a name and as the
  # program with the guard written as its body (`plain`, the order nixpkgs gives), for content nested in it too. RED
  # with the value published at another import depth than its neighbours: `[ "g" "v" ]`.
  flake.tests.one-form-whether-joined.test-a-named-value-in-a-guard-stands-where-it-is-written =
    let
      marks = x: { nixos.marks = [ x ]; };
      at =
        wrap: x:
        (read {
          igloo.includes = [ (wrap (marks "g" // { includes = [ x ]; })) ];
          iceberg = { };
        }).marks;
      forms = x: {
        guarded = at (guard isIgloo) x;
        plain = at (b: b) x;
      };
      both = l: {
        guarded = l;
        plain = l;
      };
    in
    {
      expr = {
        named = forms v;
        unnamed = forms (marks "v");
        nested = forms vn;
        # in the output of a door body
        fired =
          (read {
            igloo.includes = [
              (guard isIgloo (
                term.ref (
                  builtins.toJSON {
                    declared = {
                      reads = [ "host" ];
                      site = "out";
                    };
                  }
                )
              ))
            ];
            a = marks "a";
            iceberg = { };
          }).marks;
        # written beside the guard, where the aspect type has folded it: it is not moved again
        beside =
          (read (
            genMerge.mkMerge [
              {
                igloo.includes = [ "ed" ];
                a = marks "a";
                iceberg = { };
                ed.includes = [
                  v
                  "a"
                ];
              }
              { ed = guard isIgloo (marks "g"); }
            ]
          )).marks;
      };
      expected = {
        named = both [
          "v"
          "g"
        ];
        unnamed = both [
          "v"
          "g"
        ];
        nested = both [
          "vn-inner"
          "vn"
          "g"
        ];
        fired = [
          "v"
          "a"
          "u"
          "g"
        ];
        beside = [
          "a"
          "v"
          "g"
        ];
      };
    };

  # A named value in igloo's guard that includes a guard by key: igloo still evaluates, and as it
  # does alone, when iceberg includes the same value.
  flake.tests.one-form-whether-joined.test-a-guard-inside-a-guarded-value-still-answers = {
    # caught, so a refusal fails the cell instead of crashing the batch asserter
    expr =
      let
        r = builtins.tryEval (
          let
            v' = {
              joined = (read (guardHoldsGuard [ vG ])).marks;
              sameAsAlone = sameAsAlone (guardHoldsGuard [ vG ]);
            };
          in
          builtins.deepSeq v' v'
        );
      in
      if r.success then r.value else "REFUSED";
    expected = {
      joined = [
        "gg"
        "vG"
        "a"
        "g"
        "igloo"
      ];
      sameAsAlone = true;
    };
  };

  # AMONG ONE DECLARATION'S INLINE GUARDS THE FIRST WRITTEN COPY WINS, however many unrelated
  # includes precede them: guard copies are read in the order of the declaring guard's id, include
  # positions compared as numbers, and an inline guard's id carries its include position. Of two
  # copies Nix calls equal the host receives the first in that order; they can differ in what `==`
  # ignores (a number's form, and above 2^53 its value; a string's store dependency; a package's
  # attributes besides its output path).
  flake.tests.one-form-whether-joined.test-tenth-form-the-first-written-copy-wins = {
    expr = map (k: (tenthAt k).ns) tenthCounts;
    expected = map (_: [ "int:1" ]) tenthCounts;
  };

  # ...and the number and order of modules do not move: the same guard marks and one `w`, in the
  # same order, for every count, with the unrelated values all delivered.
  flake.tests.one-form-whether-joined.test-tenth-order-unrelated-includes-move-nothing = {
    expr = {
      order = map tenthOrder tenthCounts;
      unrelated = map (k: builtins.length (tenthUnrelated k)) tenthCounts;
    };
    expected = {
      order = map (_: tenthOrder 0) tenthCounts;
      unrelated = tenthCounts;
    };
  };

  # A mixed table (a static declaration and an instance vertex holding one named value) reads the
  # static copy first, in either spelling.
  flake.tests.one-form-whether-joined.test-a-mixed-reach-reads-the-static-copy-first = {
    expr = [
      (alone (mixed (w 1.0) (w 1))).ns
      (alone (mixed (w 1) (w 1.0))).ns
    ];
    expected = [
      [ "float:1.0" ]
      [ "int:1" ]
    ];
  };

  # A static fleet answers as main does: the static table keeps the static entries in their order,
  # each host receiving `v` once. The expected value is main's (gen-delivery 4fccde5), and the
  # reviewed Part A's before the static table.
  flake.tests.one-form-whether-joined.test-a-static-fleet-answers-as-main = {
    expr = map staticRead [
      "s0"
      "s1"
      "s2"
    ];
    expected =
      map
        (_: {
          marks = [
            "b-inner"
            "v"
            "c"
            "b"
            "a"
          ];
          genMergeMarks = [
            "b-inner"
            "v"
            "c"
            "b"
            "a"
          ];
          ids = 5;
        })
        [
          "s0"
          "s1"
          "s2"
        ];
  };

  # Eight equal hosts get ONE answer: guards declared as separate aspects are read in the order of
  # their aspect ids (`gf` before `gi`, so the float, though `gi` is written first), never of the
  # host's instance ids.
  flake.tests.one-form-whether-joined.test-eight-equal-hosts-one-answer = {
    expr = {
      distinct = builtins.length (prelude.unique eightAnswers);
      answer = builtins.head eightAnswers;
    };
    expected = {
      distinct = 1;
      answer = [ "float:1.0" ];
    };
  };

  # THE ID FOLLOWS THE JOIN; THE CONTENT DOES NOT. Joined, igloo names `v` by iceberg's class id;
  # alone, by its own content-qualified id. igloo's own element is what it receives, never the
  # class's other member: with iceberg's class holding `w 1.0` and `w 1` (`==`-equal, one class),
  # igloo's `w 1` joins it and still receives `1`, in either declaration order.
  flake.tests.one-form-whether-joined.test-joined-content-is-this-nodes-own = {
    expr = {
      idIsIcebergs = last orderJoined.ids == builtins.head orderJoined.icebergIds;
      idAloneDiffers = last orderBase.ids != last orderJoined.ids;
      contentBase = contentBase.ns;
      contentA = contentJoinedA.ns;
      contentB = contentJoinedB.ns;
    };
    expected = {
      idIsIcebergs = true;
      idAloneDiffers = true;
      contentBase = [ "int:1" ];
      contentA = [ "int:1" ];
      contentB = [ "int:1" ];
    };
  };
}
