# A NODE'S OWN DIFFERING COPIES EACH ARRIVE, each under its own occurrence key.
#
# gen-aspects classes a named value fleet-wide by `==`: copies that compare equal anywhere in the tree
# are one class, one id. `==` is not transitive over numbers past 2^53, so another node's copy can
# make two copies this node wrote, which differ, into one class. Delivery compares a node's own copies
# of one id with each other, in reading order: a copy equal to one already delivered is dropped with
# what it holds, and any other arrives. A later copy's `elementIds` entry is `{ id; copy; }`.
# What a copy holds is read from that copy, never from the class's node.
#
# Every arm is held to igloo with iceberg absent. RED on Part A (gen-delivery 3036b572 over gen-aspects
# 0a34347): two differing copies arrive as one module; a copy's nested value follows another node's
# copy, so igloo loses or doubles a module; a guard written inside a named value stops igloo once
# iceberg includes the same value.
{
  genDeliveryWith,
  scope,
  aspects,
  genMerge,
  nixpkgs,
  ...
}:
let
  inherit (aspects) guard pred;
  inherit (nixpkgs) lib;
  t = genMerge.types;
  cnf.keySemantics.nixos.category = "class";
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
  projectWith =
    sc: order: values:
    (genDeliveryWith sc).project {
      inherit order;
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
            cuts = { };
          }
          (
            builtins.mapAttrs (h: v: {
              members = v.aspects;
              sources.host = src h;
            }) values.hosts
          );
      selectNodes = _: values.hosts;
    } cnf values;
  fleet = {
    igloo.aspects = [ "igloo" ];
    iceberg.aspects = [ "iceberg" ];
  };
  # igloo's delivered modules, read through nixpkgs' module system; `ns` renders each value with its
  # type, so `1` and `1.0` differ. A refusal reads "REFUSED".
  readOrdered =
    sc: order: hosts': as:
    let
      p = projectWith sc order (ev [
        {
          aspects = as;
          hosts = hosts';
        }
      ]);
      ids = p.nodes.igloo.elementIds.nixos;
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
          }
        ]
        ++ p.nodes.igloo.classes.nixos;
      };
      r = {
        marks = np.config.marks;
        ns = map (x: "${builtins.typeOf x}:${builtins.toJSON x}") np.config.ns;
        kinds = map builtins.typeOf ids;
        inherit ids;
      };
      tried = builtins.tryEval (builtins.deepSeq r r);
    in
    if tried.success then tried.value else "REFUSED";
  readWith = sc: readOrdered sc "shortlex";
  # igloo beside iceberg, and igloo alone (iceberg undeclared): the oracle every arm is held to.
  beside = icebergIncludes: as: readWith scope fleet (as // { iceberg.includes = icebergIncludes; });
  alone = as: readWith scope { igloo.aspects = [ "igloo" ]; } (as // { iceberg = { }; });
  # what igloo receives, alone and beside, and whether the two agree in marks and values
  seen =
    icebergIncludes: as:
    let
      a = alone as;
      b = beside icebergIncludes as;
      out = r: if builtins.isAttrs r then { inherit (r) marks ns; } else r;
    in
    {
      alone = out a;
      same = out a == out b;
    };
  # igloo's own aspect, which reaches `a`, `b` and `c` after what it writes itself
  igloo = own: {
    nixos.marks = [ "igloo" ];
    includes = own ++ [
      "a"
      "b"
      "c"
    ];
  };
  at =
    {
      own ? [ ],
      a ? [ ],
      b ? [ ],
      c ? [ ],
      extra ? { },
    }:
    {
      igloo = igloo own;
      a.includes = a;
      b.includes = b;
      c.includes = c;
    }
    // extra;

  isIgloo = pred.eq [
    "host"
    "name"
  ] "igloo";
  big = 9007199254740993;
  mid = 9007199254740992;
  flo = 9007199254740992.0;
  # Two texts of one value at two places: `n1` and `n2` are equal and have distinct positions.
  n1 = x: {
    name = "n";
    nixos.ns = [ x ];
  };
  n2 = x: {
    name = "n";
    nixos.ns = [ x ];
  };
  o = kid: {
    name = "o";
    nixos.marks = [ "o" ];
    includes = [ kid ];
  };
  vP = kid: {
    name = "vP";
    nixos.marks = [ "vP" ];
    includes = [ kid ];
  };
  w = kid: {
    name = "w";
    includes = [
      {
        nixos.marks = [ "u" ];
        includes = [ (vP kid) ];
      }
    ];
  };
  any = m: guard (pred.has "host") { nixos.marks = [ m ]; };
  numg = x: guard (pred.has "host") { nixos.ns = [ x ]; };
  G =
    m: xs:
    guard isIgloo {
      nixos.marks = [ m ];
      includes = xs;
    };
  # a named value with no source position for its `name`
  np0 =
    x:
    builtins.listToAttrs [
      {
        name = "name";
        value = "n";
      }
      {
        name = "nixos";
        value.ns = [ x ];
      }
    ];

  # PROBLEM 1. igloo writes `n big` and `n mid`, which differ; iceberg writes `n flo`, equal to both.
  p1 = at {
    a = [
      (n1 big)
      (n1 mid)
    ];
  };
  p1Alone = alone p1;
  p1Beside = beside [ (n1 flo) ] p1;
  # igloo's entries: its own aspect's, then the two copies'
  p1Later = builtins.elemAt p1Beside.ids 2;

  # SELF-INCLUDE: a named value that includes itself, directly and through one step.
  selfDirect =
    let
      s = {
        name = "s";
        nixos.marks = [ "s" ];
        includes = [ s ];
      };
    in
    s;
  selfStep =
    let
      s = {
        name = "s";
        nixos.marks = [ "s" ];
        includes = [ tt ];
      };
      tt = {
        name = "t";
        nixos.marks = [ "t" ];
        includes = [ s ];
      };
    in
    s;

  # The check "everything reached is delivered", with a fault injected into the order query: it loses
  # every item keyed under the named value `n`. Delivery must refuse, never answer short.
  lose =
    re: sc:
    sc
    // {
      resolve =
        q: g: start:
        let
          r = sc.resolve q g start;
        in
        if start == "[]" then
          r // { answers = builtins.filter (a: builtins.match re a.node == null) r.answers; }
        else
          r;
    };
  # THREE EQUAL OUTER VALUES. `ob big` and `ob mid` differ, iceberg's `ob flo` equals both, and each
  # holds an `n` of its own text. A third copy, `ob mid` again, is dropped with what it holds; the
  # later delivered copy's `n` arrives, in either order, with or without a guard.
  ob = x: kid: {
    name = "ob";
    nixos.ns = [ x ];
    includes = [ kid ];
  };
  laterAs =
    guarded: third:
    at {
      a = [ (ob big (n1 1)) ];
      b = [ (ob mid (n2 1)) ];
      c = (if third then [ (ob mid (n2 1)) ] else [ ]) ++ (if guarded then [ (any "g") ] else [ ]);
    };
  laterRead =
    order: guarded: third:
    let
      r = readOrdered scope order fleet (
        laterAs guarded third // { iceberg.includes = [ (ob flo (n1 1)) ]; }
      );
    in
    if builtins.isAttrs r then
      {
        inherit (r) ns;
        marks = builtins.filter (m: m != "igloo") r.marks;
      }
    else
      r;
  laterArms = guarded: {
    thirdDropped = laterRead "shortlex" guarded true;
    preorder = laterRead "preorder" guarded true;
    noThird = laterRead "shortlex" guarded false;
  };
  # A guard declared as an aspect, written by key inside a guard inside a named value, twice.
  inGuardByKey = vP (
    guard (pred.has "host") {
      nixos.marks = [ "x" ];
      includes = [ "nm" ];
    }
  );
  parityAs =
    guarded: kid:
    at {
      own = if guarded then [ (any "g") ] else [ ];
      a = [ (o (n1 1)) ];
      b = [ (o (kid 1)) ];
    };
  parityCount =
    sc: guarded: kid:
    let
      r = readWith sc { igloo.aspects = [ "igloo" ]; } (parityAs guarded kid // { iceberg = { }; });
    in
    if builtins.isAttrs r then builtins.length r.ids else r;
  parityArms = sc: [
    (parityCount sc false n1)
    (parityCount sc false n2)
    (parityCount sc true n1)
    (parityCount sc true n2)
  ];
in
{
  # Both differing copies arrive, alone and beside iceberg. Beside iceberg they share iceberg's id:
  # the first entry is the id, the later one `{ id; copy; }`.
  flake.tests.own-copies-each-arrive.test-two-differing-copies-both-arrive = {
    expr = {
      alone = p1Alone.ns;
      beside = p1Beside.ns;
      aloneKinds = p1Alone.kinds;
      besideKinds = p1Beside.kinds;
      laterCopy = p1Later.copy or p1Later;
      laterIdIsFirst = (p1Later.id or p1Later) == builtins.elemAt p1Beside.ids 1;
    };
    expected = {
      alone = [
        "int:9007199254740992"
        "int:9007199254740993"
      ];
      beside = [
        "int:9007199254740992"
        "int:9007199254740993"
      ];
      aloneKinds = [
        "string"
        "string"
        "string"
      ];
      besideKinds = [
        "string"
        "string"
        "set"
      ];
      laterCopy = 1;
      laterIdIsFirst = true;
    };
  };

  # The kept equality in its simplest form: `n 1` and `n 1.0` on one node are equal, so one arrives,
  # the first written.
  flake.tests.own-copies-each-arrive.test-equal-copies-on-one-node-arrive-once = {
    expr =
      (alone (at {
        a = [
          (n1 1)
          (n1 1.0)
        ];
      })).ns;
    expected = [ "int:1" ];
  };

  # PROBLEM 2. What a copy holds is read from that copy: `o`'s nested `n` is igloo's own, whatever
  # iceberg writes, so igloo neither loses nor doubles a module. `n1` and `n2` are two texts, so
  # `innerLose` holds two `n` values and `innerDouble` one; a value whose `name` has no position
  # behaves the same.
  flake.tests.own-copies-each-arrive.test-a-copys-nested-content-is-its-own = {
    expr = {
      innerLose = seen [ (o (n2 1)) ] (at {
        a = [ (o (n1 1)) ];
        b = [ (n2 1) ];
      });
      innerDouble = seen [ (o (n2 1)) ] (at {
        a = [ (o (n1 1)) ];
        b = [ (n1 1) ];
      });
      innerNoPos = seen [ (o (np0 1)) ] (at {
        a = [ (o (n1 1)) ];
        b = [ (n1 1) ];
      });
      innerGuard = seen [ ] (at {
        own = [ (G "g" [ (o (n2 1)) ]) ];
        a = [ (o (n1 1)) ];
      });
      innerRefuse = seen [ (o (n2 1)) ] (at {
        own = [ (G "g" [ (o (n1 1)) ]) ];
        a = [ (o (n1 1)) ];
      });
    };
    expected =
      let
        o1 = {
          marks = [
            "o"
            "igloo"
          ];
          ns = [ "int:1" ];
        };
        og = {
          marks = [
            "o"
            "igloo"
            "g"
          ];
          ns = [ "int:1" ];
        };
      in
      {
        innerLose = {
          alone = o1 // {
            ns = [
              "int:1"
              "int:1"
            ];
          };
          same = true;
        };
        innerDouble = {
          alone = o1;
          same = true;
        };
        innerNoPos = {
          alone = o1;
          same = true;
        };
        innerGuard = {
          alone = og;
          same = true;
        };
        innerRefuse = {
          alone = og;
          same = true;
        };
      };
  };

  # PROBLEM 3. A guard written inside a named value is a node in every written copy, so igloo still
  # answers, as it does alone, when iceberg includes the same value (den-hoag-99d4b). Also through an
  # unnamed value, a number guard whose copies differ in form, a value written twice (with a guard
  # included by key inside), and a value written in igloo's own guard.
  flake.tests.own-copies-each-arrive.test-a-guard-inside-a-named-value-answers-in-every-copy = {
    expr = {
      same = seen [ (vP (any "ig")) ] (at {
        a = [ (vP (any "ig")) ];
      });
      number = seen [ (vP (numg 1)) ] (at {
        a = [ (vP (numg 1.0)) ];
      });
      deep = seen [ (w (any "ig")) ] (at {
        a = [ (w (any "ig")) ];
      });
      twice = seen [ (vP (any "ig")) ] (at {
        a = [ (vP (any "ig")) ];
        b = [ (vP (any "ig")) ];
      });
      twiceNested = seen [ (vP (any "ig")) ] (at {
        own = [ "nm" ];
        a = [ inGuardByKey ];
        b = [ inGuardByKey ];
        extra.nm = guard (pred.has "host") { nixos.marks = [ "nm" ]; };
      });
      ownPlainAndGuard = seen [ (o (n2 1)) ] (at {
        own = [ (G "g" [ (o (n2 1)) ]) ];
        a = [ (o (n1 1)) ];
      });
    };
    expected =
      let
        vig = {
          marks = [
            "vP"
            "igloo"
            "ig"
          ];
          ns = [ ];
        };
      in
      {
        same = {
          alone = vig;
          same = true;
        };
        number = {
          alone = {
            marks = [
              "vP"
              "igloo"
            ];
            ns = [ "float:1.0" ];
          };
          same = true;
        };
        deep = {
          alone = {
            marks = [
              "vP"
              "u"
              "igloo"
              "ig"
            ];
            ns = [ ];
          };
          same = true;
        };
        twice = {
          alone = vig;
          same = true;
        };
        twiceNested = {
          alone = {
            marks = [
              "vP"
              "igloo"
              "x"
              "nm"
            ];
            ns = [ ];
          };
          same = true;
        };
        ownPlainAndGuard = {
          alone = {
            marks = [
              "o"
              "igloo"
              "g"
            ];
            ns = [ "int:1" ];
          };
          same = true;
        };
      };
  };

  # A named value that includes itself, directly or through one other named value, written plainly or in
  # igloo's guard, is refused, alone and beside iceberg, and never overflows the evaluator's stack. Its
  # message is pinned in tests-error.nix.
  flake.tests.own-copies-each-arrive.test-a-self-including-value-is-refused = {
    expr = {
      direct = seen [ selfDirect ] (at {
        a = [ selfDirect ];
      });
      step = seen [ selfStep ] (at {
        a = [ selfStep ];
      });
      directInGuard = seen [ selfDirect ] (at {
        own = [ (G "g" [ selfDirect ]) ];
      });
      stepInGuard = seen [ selfStep ] (at {
        own = [ (G "g" [ selfStep ]) ];
      });
    };
    expected = {
      direct = {
        alone = "REFUSED";
        same = true;
      };
      step = {
        alone = "REFUSED";
        same = true;
      };
      directInGuard = {
        alone = "REFUSED";
        same = true;
      };
      stepInGuard = {
        alone = "REFUSED";
        same = true;
      };
    };
  };

  # THE CHECK. With the order query losing every item keyed under `n`, delivery refuses, whether the
  # nested copy has `o`'s id or its own, with or without a guard; the sound query answers.
  flake.tests.own-copies-each-arrive.test-a-lost-item-is-refused = {
    expr = {
      sound = parityArms scope;
      fault = parityArms (lose ''\["@","n@.*'' scope);
    };
    expected = {
      sound = [
        3
        3
        4
        4
      ];
      fault = [
        "REFUSED"
        "REFUSED"
        "REFUSED"
        "REFUSED"
      ];
    };
  };

  # A LATER DELIVERED COPY HOLDS ITS OWN CONTENT: igloo's two differing `ob` copies share iceberg's id,
  # and the second's `n` arrives. A fault that gives a later copy no sites (in the successor rule, or in
  # the sites an item records) loses that `n`; the check refuses it, never answers short.
  flake.tests.own-copies-each-arrive.test-a-later-copys-content-arrives = {
    expr = {
      plain = laterArms false;
      guarded = laterArms true;
    };
    expected =
      let
        shortlex = [
          "int:1"
          "int:1"
          "int:9007199254740992"
          "int:9007199254740993"
        ];
        preorder = [
          "int:1"
          "int:9007199254740992"
          "int:1"
          "int:9007199254740993"
        ];
        arms = marks: {
          thirdDropped = {
            inherit marks;
            ns = shortlex;
          };
          preorder = {
            inherit marks;
            ns = preorder;
          };
          noThird = {
            inherit marks;
            ns = shortlex;
          };
        };
      in
      {
        plain = arms [ ];
        guarded = arms [ "g" ];
      };
  };
}
