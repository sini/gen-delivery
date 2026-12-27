# Supply positional evidence independently of the producer's lock.
{
  aspects,
  withAspects,
  genMerge,
  genDelivery,
  ...
}:
let
  cnf.keySemantics.c.category = "class";
  values =
    (genMerge.evalModuleTree { } [
      ((aspects.mkAspectSchema cnf).mkAspectModule { })
      {
        aspects = {
          start.description = "holder";
          seed.description = "independent";
          output.c.mark = "admitted";
        };
      }
    ]).config;
  facts = aspects.projectionFacts cnf values.aspects;
  relation = {
    vertices = { };
    instantiates = { };
    reaches = { };
    nestedAt = { };
    declined = {
      reaches = { };
      nestedAt = { };
    };
    containment = { };
    innermost = { };
  };
  run =
    {
      supported ? false,
      pending ? false,
      inverted ? false,
      remote ? false,
      cyclic ? false,
      cuts ? [ ],
      attached ? false,
      poison ? false,
    }:
    let
      tag = "conditional";
      target = if remote then "b" else "a";
      rows = {
        a.members = [ "start" ] ++ (if supported then [ "seed" ] else [ ]);
        b.members = [ "seed" ];
      };
      cond = aspects.pred.eq [ "answer" ] true;
      site = {
        kind = "element";
        inherit tag;
        pos = [ 0 ];
        request = {
          entity = target;
          view = "contained";
          aspect = "seed";
          negative = inverted;
        };
        guard = aspects.guard (if inverted then aspects.pred.not cond else cond) {
          includes = [ "output" ];
        };
        bodySites = map (id: {
          kind = "local";
          target = id;
        }) ([ "output" ] ++ (if cyclic then [ "seed" ] else [ ]));
      };
      a = aspects // {
        mkGuardVocab =
          cnf:
          let
            vocab = aspects.mkGuardVocab cnf;
          in
          vocab
          // {
            fires = throw "membership bypassed the staged guard";
            prepareFiring = g: ctx: vocab.fires ctx g;
          };
        projectionFacts = _: _: throw "a second facts read";
        instancesFor = _: _: _: _: {
          facts = facts // {
            includeSitesOf = facts.includeSitesOf // {
              start = [ site ];
            };
          };
          placed = {
            a = { };
            b = { };
          };
          placedById = {
            a = { };
            b = { };
          };
          views = {
            a = relation;
            b = if poison then throw "unrelated relation" else relation;
          };
        };
      };
    in
    (withAspects a).project {
      selectNodes = _: builtins.mapAttrs (_: row: { aspects = row.members; }) rows;
      membership = {
        inherit rows tag cuts;
        suppliers = { };
        containment = builtins.mapAttrs (name: _: {
          identity = name;
          parent = if attached && name == "b" then "a" else null;
        }) rows;
        external =
          if pending then
            [
              {
                atom = builtins.toJSON [
                  "contained"
                  "a"
                  "seed"
                ];
                verdict = "undefined";
              }
            ]
          else
            [ ];
      };
    } cnf values;
  inspect =
    args:
    let
      p = run args;
    in
    [
      (p.membership.ask "a" "seed")
      (p.membership.ask "a" "output")
      (builtins.length p.nodes.a.classes.c)
    ];
  pending = run { pending = true; };
in
{
  flake.tests.membership = {
    test-shared-answer = {
      expr = map inspect [
        { cyclic = true; }
        { supported = true; }
        { inverted = true; }
        { remote = true; }
      ];
      expected = [
        [
          false
          false
          0
        ]
        [
          true
          true
          1
        ]
        [
          false
          true
          1
        ]
        [
          false
          true
          1
        ]
      ];
    };
    test-positional-cut = {
      expr =
        map
          (
            pos:
            inspect {
              supported = true;
              cuts = [
                {
                  receiver = "a";
                  source = "start";
                  inherit pos;
                  target = "output";
                }
              ];
            }
          )
          [
            [ 0 ]
            [ 1 ]
          ];
      expected = [
        [
          true
          false
          0
        ]
        [
          true
          true
          1
        ]
      ];
    };
    test-child-and-detachment = {
      expr = map inspect [
        { attached = true; }
        { }
        {
          attached = true;
          cuts = [
            {
              receiver = "a";
              child = "b";
              target = "seed";
            }
          ];
        }
      ];
      expected = [
        [
          true
          true
          1
        ]
        [
          false
          false
          0
        ]
        [
          false
          false
          0
        ]
      ];
    };
    test-local-demand = {
      expr =
        let
          p = run { poison = true; };
        in
        [
          (builtins.length p.nodes.a.classes.c)
          (builtins.tryEval (builtins.length p.nodes.b.classes.c)).success
        ];
      expected = [
        0
        false
      ];
    };
    test-pending = {
      expr = [
        (pending.membership.verdict "a" "seed")
        (builtins.tryEval (pending.membership.ask "a" "seed")).success
        (builtins.tryEval (builtins.length pending.nodes.a.classes.c)).success
      ];
      expected = [
        "undefined"
        false
        false
      ];
    };
    test-legacy = {
      expr =
        let
          p = genDelivery.project { selectNodes = _: { a.aspects = [ "output" ]; }; } cnf values;
        in
        [
          (p ? membership)
          (builtins.length p.nodes.a.classes.c)
          (builtins.attrNames p.occurrenceGraph)
        ];
      expected = [
        false
        1
        [ "a" ]
      ];
    };
  };
}
