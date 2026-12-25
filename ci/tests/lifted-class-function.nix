# A CLASS FUNCTION IS DELIVERED WHERE IT WAS WRITTEN (den-hoag-hc8q7). A framework lowers `nixos = { host, ... }: …`
# to a child of its aspect and leaves a slot at the class key: an empty module whose `key` the child's value names
# as `__lift`. `project` puts the value in the slot. The slot and the value are written by hand here, so this file
# needs no lowering; gen-rules' `lower` pins that its lowering writes them.
#
# RED before the join: the child's value stands after the whole aspect (`h` first in the reading order).
{
  genDelivery,
  aspects,
  genMerge,
  ...
}:
let
  t = genMerge.types;
  inherit (genMerge) mkForce;
  inherit (aspects) guard pred;
  cnf = {
    keySemantics.nixos.category = "class";
    nodeKinds.host = true;
  };
  marked = n: { marks = [ n ]; };
  slot = {
    nixos.key = "slot:one";
    includes = [
      (guard (pred.has "host") {
        nixos = {
          __lift = "slot:one";
          __functionArgs = { };
          __functor = _: _: marked "h";
        };
      })
    ];
  };
  src = n: "entity:${builtins.hashString "sha256" n}";
  run = defs: runWith [ "ed" ] (map (d: { aspects.ed = d; }) defs);
  # `members`: the aspects both hosts list
  runWith = runIn "shortlex";
  runIn =
    order: members: modules:
    let
      values =
        (genMerge.evalModuleTree { } (
          [
            ((aspects.mkAspectSchema cnf).mkAspectModule { })
            {
              options.hosts = genMerge.mkOption {
                type = t.attrsOf t.raw;
                default = { };
              };
            }
            {
              hosts.box.aspects = members;
              hosts.bare.aspects = members;
            }
          ]
          ++ modules
        )).config;
      p = genDelivery.project {
        inherit order;
        selectNodes = v: v.hosts;
        instances =
          aspects.instancesFor cnf values.aspects
            {
              suppliers.${src "box"}.host = "hbox";
              containment = { };
            }
            {
              box = {
                sources.host = src "box";
                inherit members;
              };
              bare = {
                sources = { };
                inherit members;
              };
            };
      } cnf values;
      of = n: p.nodes.${n}.classes.nixos or [ ];
    in
    {
      box =
        (genMerge.evalModuleTree { } ([ { freeformType = t.lazyAttrsOf t.anything; } ] ++ of "box"))
        .config.marks or [ ];
      bare =
        (genMerge.evalModuleTree { } ([ { freeformType = t.lazyAttrsOf t.anything; } ] ++ of "bare"))
        .config.marks or [ ];
      aligned = builtins.length (of "box") == builtins.length p.nodes.box.elementIds.nixos;
    };
  a.nixos = marked "a";
  b.nixos = marked "b";
  # `other` holds the function and `a`; `ed` takes from it by value
  other = {
    aspects.other = {
      inherit (slot) nixos;
      includes = slot.includes ++ [ "a" ];
    };
    aspects.a = a;
  };
  copy =
    f:
    { config, ... }:
    {
      aspects.ed = f config.aspects.other;
    };
  copied =
    members: f: more:
    (runWith members (
      [
        other
        (copy f)
      ]
      ++ more
    )).box;
in
{
  flake.tests.lifted-class-function = {
    # where the plain definition would stand: `[ a h b ]` reads `b h a`; a host that supplies nothing gets no value
    test-between-two-definitions = {
      expr = run [
        a
        slot
        b
      ];
      expected = {
        box = [
          "b"
          "h"
          "a"
        ];
        bare = [
          "b"
          "a"
        ];
        aligned = true;
      };
    };
    test-first-and-last = {
      expr = {
        first =
          (run [
            slot
            a
          ]).box;
        last =
          (run [
            a
            slot
          ]).box;
      };
      expected = {
        first = [
          "a"
          "h"
        ];
        last = [
          "h"
          "a"
        ];
      };
    };
    # a sibling's `mkForce` replaces the function's value, as it replaces a plain definition's
    test-a-siblings-force-covers-it = {
      expr =
        (run [
          slot
          { nixos = mkForce (marked "f"); }
        ]).box;
      expected = [ "f" ];
    };

    # AN ASPECT THAT TAKES THE FUNCTION'S ELEMENT BY VALUE delivers it: the slot is the other aspect's, so its absence
    # here says nothing. RED before: the element was emptied for a slot nobody had, and `h` was gone without a message.
    test-a-copy-delivers-the-function = {
      expr = builtins.mapAttrs (_: f: copied [ "ed" ] f [ ]) {
        inherited = o: { inherit (o) nixos includes; };
        includes = o: { inherit (o) includes; };
        appended = o: { includes = o.includes ++ [ b ]; };
        updated = o: o // { description = "ed"; };
        class = o: o // b;
        forced = o: o // { nixos = mkForce { }; };
        nested = o: { includes = [ { inherit (o) nixos includes; } ]; };
      };
      expected = {
        inherited = [
          "h"
          "a"
        ];
        includes = [
          "a"
          "h"
        ];
        appended = [
          "b"
          "a"
          "h"
        ];
        updated = [
          "h"
          "a"
        ];
        class = [
          "h"
          "a"
          "b"
        ];
        forced = [
          "h"
          "a"
        ];
        nested = [
          "h"
          "a"
        ];
      };
    };
    # `mkForce` drops the functions of the aspect it stands in, and no copy of them: a copy does not ask its source, so
    # it is delivered whatever became of the function there. Nor does it reach a function this aspect took from another.
    # Where the source and a copy of it both reach the host, the copy still brings the function.
    test-a-force-covers-its-own-aspect-only =
      let
        force = n: { aspects.${n}.nixos = mkForce { }; };
        inc = o: { inherit (o) includes; };
        named = o: o // { description = "ed"; };
      in
      {
        expr = {
          here = copied [ "ed" ] inc [ (force "ed") ];
          there = copied [ "ed" ] inc [ (force "other") ];
          bothListed = copied [ "ed" "other" ] inc [ (force "other") ];
          updated = copied [ "ed" "other" ] named [ (force "other") ];
          withoutTheClass = copied [ "ed" "other" ] (o: removeAttrs o [ "nixos" ]) [ (force "other") ];
          once = copied [ "ed" "other" ] named [ ];
          own = copied [ "other" ] inc [ (force "other") ];
        };
        expected = {
          here = [
            "a"
            "h"
          ];
          there = [
            "a"
            "h"
          ];
          bothListed = [
            "a"
            "h"
          ];
          updated = [
            "h"
            "a"
          ];
          withoutTheClass = [
            "h"
            "a"
          ];
          # delivered once, in the slot of the aspect that wrote it
          once = [
            "a"
            "h"
          ];
          own = [ "a" ];
        };
      };
    # A copy of both keys stands where the class value was copied, before a function the aspect writes itself, as the
    # same content written plainly does (`plain`: no function anywhere). RED before: the copy came after `own`.
    test-a-copy-of-both-keys-keeps-its-place = {
      expr =
        let
          both = o: { inherit (o) nixos includes; };
          own = {
            nixos.key = "slot:own";
            includes = [
              (guard (pred.has "host") {
                nixos = {
                  __lift = "slot:own";
                  __functionArgs = { };
                  __functor = _: _: marked "own";
                };
              })
            ];
          };
          written = members: (copied members both [ { aspects.ed = own; } ]);
          plain =
            members:
            (runWith members [
              {
                aspects.other = {
                  nixos = marked "h";
                  includes = [ "a" ];
                };
                aspects.a = a;
              }
              (copy both)
              { aspects.ed.nixos = marked "own"; }
            ]).box;
        in
        {
          alone = {
            function = written [ "ed" ];
            plain = plain [ "ed" ];
          };
          sourceListed = {
            function = written [
              "ed"
              "other"
            ];
            plain = plain [
              "ed"
              "other"
            ];
          };
        };
      expected =
        let
          same = v: {
            function = v;
            plain = v;
          };
        in
        {
          alone = same [
            "h"
            "a"
            "own"
          ];
          sourceListed = same [
            "h"
            "a"
            "h"
            "own"
          ];
        };
    };
    # The same function copied more than once into one aspect: each copy stands in its own slot. RED before: `a h h`.
    # `fewerSlots`: a copy without its slot. Nothing is left out, the slot takes both.
    test-each-of-several-copies-stands-in-its-slot = {
      expr =
        let
          both = o: { inherit (o) nixos includes; };
          runs = more: copied [ "ed" ] both more;
          again = copy both;
          p.aspects.ed.nixos = marked "p";
        in
        {
          two = runs [ again ];
          apart = runs [
            p
            again
          ];
          three = runs [
            again
            again
          ];
          inOneDefinition = copied [ "ed" ] (o: {
            nixos = genMerge.mkMerge [
              o.nixos
              o.nixos
            ];
            includes = o.includes ++ o.includes;
          }) [ ];
          # two functions of one name, as two separate evaluations count them: each is delivered
          oneName =
            let
              named = n: {
                nixos.key = "slot:one";
                includes = [
                  (guard (pred.has "host") {
                    nixos = {
                      __lift = "slot:one";
                      __functionArgs = { };
                      __functor = _: _: marked n;
                    };
                  })
                ];
              };
            in
            builtins.sort builtins.lessThan
              (run [
                (named "h")
                (named "k")
              ]).box;
          fewerSlots = runs [
            (copy (o: {
              inherit (o) includes;
            }))
          ];
        };
      expected = {
        two = [
          "h"
          "h"
          "a"
        ];
        apart = [
          "h"
          "h"
          "a"
          "p"
        ];
        three = [
          "h"
          "h"
          "h"
          "a"
        ];
        inOneDefinition = [
          "h"
          "h"
          "a"
        ];
        oneName = [
          "h"
          "k"
        ];
        fewerSlots = [
          "h"
          "h"
          "a"
        ];
      };
    };
    # A function written inside an unnamed function of an `includes` list: its slot and its element are both in that
    # function's body. RED in an earlier form of this repair: it was taken for the outer aspect's, and was gone.
    test-a-function-inside-an-unnamed-function = {
      expr =
        let
          outer =
            more:
            guard (pred.has "host") {
              nixos.key = "slot:one";
              includes = more ++ [
                {
                  nixos = {
                    __lift = "slot:one";
                    __functionArgs = { };
                    __functor = _: _: marked "h";
                  };
                }
              ];
            };
        in
        {
          written = (run [ { includes = [ (outer [ ]) ]; } ]).box;
          withIncludes =
            (run [
              {
                includes = [
                  (outer [ b ])
                  a
                ];
              }
            ]).box;
          # the same content written plainly in the unnamed function
          plainWithIncludes =
            (run [
              {
                includes = [
                  (guard (pred.has "host") {
                    nixos = marked "h";
                    includes = [ b ];
                  })
                  a
                ];
              }
            ]).box;
          insideAPart = (run [ { includes = [ { includes = [ (outer [ ]) ]; } ]; } ]).box;
          copied =
            (runWith
              [ "ed" ]
              [
                { aspects.other.includes = [ (outer [ ]) ]; }
                ({ config, ... }: { aspects.ed = { inherit (config.aspects.other) includes; }; })
              ]
            ).box;
        };
      expected = {
        written = [ "h" ];
        withIncludes = [
          "b"
          "a"
          "h"
        ];
        plainWithIncludes = [
          "b"
          "a"
          "h"
        ];
        insideAPart = [ "h" ];
        copied = [ "h" ];
      };
    };
    # What cannot be told is delivered: a function in an unnamed function whose body holds no content of the class.
    test-a-function-without-a-slot-is-delivered = {
      expr =
        (run [
          {
            includes = [
              (guard (pred.has "host") {
                includes = [
                  {
                    nixos = {
                      __lift = "slot:none";
                      __functionArgs = { };
                      __functor = _: _: marked "h";
                    };
                  }
                ];
              })
            ];
          }
        ]).box;
      expected = [ "h" ];
    };
    # Two levels down in one function's result: the slot is in the unnamed part, not at the result's root. The place is
    # the plain form's (`plain`: no function in it).
    test-a-function-in-a-part-of-a-result = {
      expr =
        let
          result =
            part:
            (run [
              {
                includes = [
                  (guard (pred.has "host") {
                    includes = [
                      part
                      b
                    ];
                  })
                  a
                ];
              }
            ]).box;
        in
        {
          function = result {
            nixos.key = "slot:one";
            includes = [
              a
              {
                nixos = {
                  __lift = "slot:one";
                  __functionArgs = { };
                  __functor = _: _: marked "h";
                };
              }
            ];
          };
          plain = result {
            nixos = marked "h";
            includes = [ a ];
          };
        };
      expected = {
        function = [
          "a"
          "b"
          "h"
          "a"
        ];
        plain = [
          "a"
          "b"
          "h"
          "a"
        ];
      };
    };
    # A VALUE THAT WAS FIRED, given as a definition: its function arrives applied, an element without an instance, and its
    # slot inside the class value. It stands where the same content written plainly does, also at a host that reaches no
    # instance (`bare`). RED before: `h` was gone beside a function of the aspect's own, and out of its place without one.
    test-a-fired-value-as-a-definition =
      let
        fired = content: more: {
          nixos.imports = [
            {
              _file = "<fired>";
              imports = [ content ];
            }
          ];
          includes = more ++ [ a ];
        };
        function = fired { key = "slot:fired"; } [
          {
            nixos = {
              __lift = "slot:fired";
              __functionArgs = { };
              __functor = _: _: marked "h";
            };
          }
        ];
        plain = fired (marked "h") [ ];
        read = r: { inherit (r) box bare; };
        both = f: {
          function = f function;
          plain = f plain;
        };
        same = v: {
          function = v;
          plain = v;
        };
      in
      {
        expr = {
          list = both (
            v:
            read (run [
              v
              { includes = [ b ]; }
            ])
          );
          ownFunction = both (
            v:
            read (run [
              v
              slot
              { includes = [ b ]; }
            ])
          );
        };
        expected = {
          list = same {
            box = [
              "h"
              "b"
              "a"
            ];
            bare = [
              "h"
              "b"
              "a"
            ];
          };
          ownFunction = same {
            box = [
              "h"
              "b"
              "a"
              "h"
            ];
            bare = [
              "h"
              "b"
              "a"
            ];
          };
        };
      };
    # A CLASS EMPTIED WHERE THE FUNCTION WAS WRITTEN. `mkForce null` leaves no content at all. A value marked `__lift` had a
    # slot, so there the empty class has lost it. A copy is delivered all the same. RED before: `h` came back at its source.
    test-an-emptied-class-drops-its-function =
      let
        none = {
          aspects.other.nixos = mkForce null;
        };
      in
      {
        expr = {
          source = (runWith [ "other" ] [ other none ]).box;
          both = copied [ "ed" ] (o: { inherit (o) nixos includes; }) [ none ];
          includes = copied [ "ed" ] (o: { inherit (o) includes; }) [ none ];
          updated = copied [ "ed" ] (o: o // { description = "ed"; }) [ none ];
        };
        expected =
          let
            copy = [
              "a"
              "h"
            ];
          in
          {
            source = [ "a" ];
            both = copy;
            includes = copy;
            # another aspect whole, so what it holds lies one import deeper than `a`, which it lists by name
            updated = [
              "h"
              "a"
            ];
          };
      };
    # A SOURCE THAT REFUSES is not asked: a copy of its `includes` alone is delivered, and taking the refused class as
    # well is refused.
    test-a-refused-source-does-not-fail-its-copy = {
      expr =
        let
          of =
            f:
            builtins.tryEval (
              let
                r = copied [ "ed" ] f [ { aspects.other.nixos = genMerge.mkIf (throw "refused") { }; } ];
              in
              builtins.deepSeq r r
            );
        in
        {
          includes =
            (of (o: {
              inherit (o) includes;
            })).value;
          both =
            (of (o: {
              inherit (o) nixos includes;
            })).success;
        };
      expected = {
        includes = [
          "a"
          "h"
        ];
        both = false;
      };
    };
    # TWO REGISTRIES, ONE NAME. A position leaves out the registry, so `reg.other` and `aspects.other` have the same one.
    # The function comes from `reg.other`; that this tree's `other` holds no slot says nothing about it. RED where a
    # copy asks the aspect its position names: `h` was gone, without a message, from every copy but one of both keys.
    test-another-registrys-aspect-of-the-same-name =
      let
        of =
          f:
          (runWith
            [ "ed" ]
            [
              {
                options.reg = genMerge.mkOption {
                  type = aspects.aspectsRoot cnf;
                  default = { };
                };
              }
              {
                reg.other = {
                  inherit (slot) nixos;
                  includes = slot.includes ++ [ "a" ];
                };
              }
              {
                aspects.other.nixos = marked "mine";
                aspects.a = a;
              }
              ({ config, ... }: { aspects.ed = f config.reg.other; })
            ]
          ).box;
      in
      {
        expr = {
          includes = of (o: {
            inherit (o) includes;
          });
          appended = of (o: {
            includes = o.includes ++ [ b ];
          });
          whole = of (o: o);
          updated = of (o: o // { description = "ed"; });
          both = of (o: {
            inherit (o) nixos includes;
          });
        };
        expected = {
          includes = [
            "a"
            "h"
          ];
          appended = [
            "b"
            "a"
            "h"
          ];
          whole = [
            "h"
            "a"
          ];
          updated = [
            "h"
            "a"
          ];
          both = [
            "h"
            "a"
          ];
        };
      };
    # ANOTHER EVALUATION (another flake's registry) numbers its modules as this one does, so its `other` and this tree's
    # can hold different functions at one position. This tree's was dropped; the one copied was not. RED where a
    # position is taken for a proof: the copied function was the dropped one, and `h` was gone without a message.
    test-another-evaluations-function-at-the-same-position =
      let
        of = name: body: {
          aspects.other = {
            nixos.key = name;
            includes = [
              (guard (pred.has "host") {
                nixos = {
                  __lift = name;
                  __functionArgs = { };
                  __functor = body;
                };
              })
              "a"
            ];
          };
        };
        ours = _: _: marked "ours";
        # its modules stand where `runWith` puts this tree's: three before, then `other`
        foreign =
          (genMerge.evalModuleTree { } [
            ((aspects.mkAspectSchema cnf).mkAspectModule { })
            { }
            { }
            (of "slot:theirs" (_: _: marked "h"))
          ]).config.aspects.other;
        copy =
          v:
          (runWith
            [ "ed" ]
            [
              (of "slot:ours" ours)
              { aspects.other.nixos = mkForce { }; }
              { aspects.a = a; }
              { aspects.ed = v; }
            ]
          ).box;
        position = v: (builtins.head v.includes).meta.loc;
      in
      {
        expr = {
          samePosition =
            position foreign == position
              (genMerge.evalModuleTree { } [
                ((aspects.mkAspectSchema cnf).mkAspectModule { })
                { }
                { }
                (of "slot:ours" ours)
              ]).config.aspects.other;
          includes = copy { inherit (foreign) includes; };
          whole = copy foreign;
          updated = copy (foreign // { description = "ed"; });
        };
        expected = {
          samePosition = true;
          includes = [
            "a"
            "h"
          ];
          whole = [
            "h"
            "a"
          ];
          updated = [
            "h"
            "a"
          ];
        };
      };
    # THE ELEMENT IN ONE ASPECT, THE SLOT IN ANOTHER. `other` takes the element of `reg.other` with another class value;
    # `ed` takes the class value alone. The function stands in `ed`, as the same content written plainly does (`plain`).
    # RED before: `other`'s own class has no slot, so the function was dropped, though `ed`'s stood unfilled at this host.
    test-a-function-whose-slot-stands-in-another-aspect =
      let
        of =
          members: f:
          let
            at =
              source:
              (runWith members [
                {
                  options.reg = genMerge.mkOption {
                    type = aspects.aspectsRoot cnf;
                    default = { };
                  };
                }
                {
                  reg.other = source // {
                    includes = source.includes or [ ] ++ [ "a" ];
                  };
                  reg.b = b;
                  aspects.a = a;
                }
                ({ config, ... }: { aspects = f config.reg; })
              ]).box;
          in
          {
            function = at slot;
            plain = at { nixos = marked "h"; };
          };
        swapped = o: { inherit (o.b) nixos; };
        same = v: {
          function = v;
          plain = v;
        };
      in
      {
        expr = {
          slotAlone = of [ "other" "ed" ] (r: {
            other = r.other // swapped r;
            ed = { inherit (r.other) nixos; };
          });
          inAPart = of [ "other" "ed" ] (r: {
            other = r.other // swapped r;
            ed.includes = [ { inherit (r.other) nixos; } ];
          });
          # `ed` brings the function itself, so its slot is filled: once
          both = of [ "other" "ed" ] (r: {
            other = r.other // swapped r;
            ed = { inherit (r.other) nixos includes; };
          });
          twoSlots = of [ "other" "ed" "more" ] (r: {
            other = r.other // swapped r;
            ed = { inherit (r.other) nixos; };
            more = { inherit (r.other) nixos; };
          });
        };
        expected = {
          slotAlone = same [
            "h"
            "b"
            "a"
          ];
          inAPart = same [
            "h"
            "b"
            "a"
          ];
          both = same [
            "h"
            "b"
            "a"
          ];
          twoSlots = same [
            "h"
            "h"
            "b"
            "a"
          ];
        };
      };
    # A GUARD HAS THE SOURCE'S NAME. `ed` and `more` are whole copies of `reg.other`; this tree's own `other` is a guard and is
    # listed too. The function stands in the slot of each copy, as the same content written plainly does. RED where only a
    # static aspect is looked for at the position: the function arrived once, in its own place.
    test-two-copies-beside-a-guard-of-the-same-name = {
      expr =
        let
          of =
            source:
            (runWith
              [ "other" "ed" "more" ]
              [
                {
                  options.reg = genMerge.mkOption {
                    type = aspects.aspectsRoot cnf;
                    default = { };
                  };
                }
                {
                  reg.other = source // {
                    includes = source.includes or [ ] ++ [ "a" ];
                  };
                  aspects.other = guard (pred.has "host") { nixos = marked "g"; };
                  aspects.a = a;
                }
                (
                  { config, ... }:
                  {
                    aspects.ed = config.reg.other;
                    aspects.more = config.reg.other;
                  }
                )
              ]
            ).box;
        in
        {
          function = of slot;
          plain = of { nixos = marked "h"; };
        };
      expected =
        let
          v = [
            "h"
            "h"
            "a"
            "g"
          ];
        in
        {
          function = v;
          plain = v;
        };
    };
    # A NAME IS NOT READ. The function comes from `reg.other`; this tree's own `other` throws, and no member lists it. RED
    # where the aspect a position names is looked up before asking whether it is delivered here: the host was refused.
    # A host that lists this tree's `other` is refused, by its error.
    test-a-copy-does-not-read-the-aspect-that-shares-its-name =
      let
        of =
          members: bad: f:
          let
            r =
              (runWith members [
                {
                  options.reg = genMerge.mkOption {
                    type = aspects.aspectsRoot cnf;
                    default = { };
                  };
                }
                {
                  reg.other = {
                    inherit (slot) nixos;
                    includes = slot.includes ++ [ "a" ];
                  };
                  aspects.a = a;
                }
                { aspects.other = bad; }
                ({ config, ... }: { aspects.ed = f config.reg.other; })
              ]).box;
            t = builtins.tryEval (builtins.deepSeq r r);
          in
          if t.success then t.value else "REFUSED";
        ways = {
          whole = o: o;
          updated = o: o // { description = "ed"; };
          class = o: o // b;
          nested = o: {
            sub = o;
            includes = [ "ed/sub" ];
          };
        };
        rows = members: bad: builtins.mapAttrs (_: of members bad) ways;
        served = {
          whole = [
            "h"
            "a"
          ];
          updated = [
            "h"
            "a"
          ];
          class = [
            "h"
            "a"
            "b"
          ];
          nested = [
            "h"
            "a"
          ];
        };
      in
      {
        expr = {
          value = rows [ "ed" ] (throw "BAD");
          condition = rows [ "ed" ] (genMerge.mkIf (throw "BAD") { });
          healthy = rows [ "ed" ] b;
          listed = rows [ "ed" "other" ] (throw "BAD");
        };
        expected = {
          value = served;
          condition = served;
          healthy = served;
          listed = builtins.mapAttrs (_: _: "REFUSED") ways;
        };
      };
    # A host reads none of the nested key here, whose class content is null in the aspect taken there and written beside it, so
    # that key alone would be refused. RED before: the host refused in every row, for the path the taken aspect brought.
    test-a-host-is-served-beside-a-key-it-does-not-read =
      let
        rows = {
          byAFunction = [ { aspects.ed = { config, ... }: a // { sub = b; }; } ];
          plain = [
            {
              aspects.ed = a // {
                sub = b;
              };
            }
          ];
          apart = [
            { aspects.ed = a; }
            { aspects.ed.sub = b; }
          ];
        };
      in
      {
        expr = builtins.mapAttrs (
          _: definitions:
          (runWith [ "ed" ] (
            [
              { aspects.other.description = "o"; }
              ({ config, ... }: { aspects.ed.sub = config.aspects.other; })
            ]
            ++ definitions
          )).box
        ) rows;
        expected = builtins.mapAttrs (_: _: [ "a" ]) rows;
      };
    # UNNAMED ELEMENTS OF AN ASPECT TAKEN BY VALUE, which holds a guard: their content lies as deep as the taken class content, as
    # nixpkgs' (the values here are its own, and main's but for `besideAFunction`). RED before: `g x un p`, and the like.
    test-the-elements-of-a-taken-guard-lie-as-deep-as-its-content =
      let
        m = n: { nixos = marked n; };
        lists = xs: { includes = xs; };
        g = guard (pred.has "host");
        rows = {
          inAPlainDefinition = {
            other = [
              (m "x" // lists [ (m "un") ])
              (g (m "g"))
            ];
            ed = [
              (m "p")
              null
            ];
          };
          inTheGuard = {
            other = [
              (m "x")
              (g (m "g" // lists [ (m "un") ]))
            ];
            ed = [
              (m "p")
              null
            ];
          };
          two = {
            other = [
              (
                m "x"
                // lists [
                  (m "un")
                  (m "vn")
                ]
              )
              (g (m "g"))
            ];
            ed = [
              (m "p")
              null
            ];
          };
          takenFirst = {
            other = [
              (m "x" // lists [ (m "un") ])
              (g (m "g"))
            ];
            ed = [
              null
              (m "p")
            ];
          };
          besideOwn = {
            other = [
              (m "x" // lists [ (m "un") ])
              (g (m "g"))
            ];
            ed = [
              (m "p" // lists [ (m "own") ])
              null
            ];
          };
          besideAFunction = {
            other = [
              (m "x" // lists [ (m "un") ])
              (g (m "g"))
            ];
            ed = [
              ({ config, ... }: m "p")
              null
            ];
          };
          inAnElement = {
            other = [
              (lists [ (m "un" // lists [ (m "in") ]) ])
              (g (m "g"))
            ];
            ed = [
              (m "p")
              null
            ];
          };
          # CONTROL: a named one is delivered where it is listed
          named = {
            other = [
              (m "x" // lists [ "a" ])
              (g (m "g"))
            ];
            ed = [
              (m "p")
              null
            ];
          };
        };
      in
      {
        expr = builtins.mapAttrs (
          _: row:
          (runWith [ "ed" ] (
            [ { aspects.a = a; } ]
            ++ map (d: { aspects.other = d; }) row.other
            ++ map (
              d:
              if d == null then ({ config, ... }: { aspects.ed = config.aspects.other; }) else { aspects.ed = d; }
            ) row.ed
          )).box
        ) rows;
        expected = {
          inAPlainDefinition = [
            "un"
            "g"
            "x"
            "p"
          ];
          inTheGuard = [
            "un"
            "g"
            "x"
            "p"
          ];
          two = [
            "vn"
            "un"
            "g"
            "x"
            "p"
          ];
          takenFirst = [
            "un"
            "g"
            "x"
            "p"
          ];
          besideOwn = [
            "un"
            "g"
            "x"
            "own"
            "p"
          ];
          besideAFunction = [
            "un"
            "g"
            "x"
            "p"
          ];
          inAnElement = [
            "in"
            "un"
            "g"
            "p"
          ];
          named = [
            "g"
            "x"
            "a"
            "p"
          ];
        };
      };
    # A chain: each link lays what it takes one import deeper once more, the unnamed elements as the content. Mutant, red here:
    # every element laid as deep as the last link's.
    test-each-link-of-a-chain-lays-the-elements-deeper =
      let
        with-element = n: u: {
          nixos = marked n;
          includes = [ { nixos = marked u; } ];
        };
      in
      {
        expr =
          (runWith
            [ "ed" ]
            [
              { aspects.other.nixos = marked "x"; }
              { aspects.other = guard (pred.has "host") (with-element "g" "un"); }
              { aspects.mid = with-element "m" "um"; }
              ({ config, ... }: { aspects.mid = config.aspects.other; })
              { aspects.ed = with-element "p" "ue"; }
              ({ config, ... }: { aspects.ed = config.aspects.mid; })
            ]
          ).box;
        expected = [
          "un"
          "g"
          "x"
          "um"
          "m"
          "ue"
          "p"
        ];
      };
    # AN ELEMENT GIVEN BY VALUE lies one import deeper than one listed by name, and one more each time an aspect that lists it is
    # taken over by value; what stands unnamed or by value inside it goes down with it, what it lists by name does not. The
    # order is nixpkgs'. RED before: the element stood where its name would stand.
    test-an-element-given-by-value-lies-deeper =
      let
        at =
          members: defs:
          (runWith members (
            [
              { aspects.r.nixos = marked "r"; }
              { aspects.q.nixos = marked "q"; }
            ]
            ++ map (f: { config, ... }: { aspects = f config.aspects; }) defs
          )).box;
        g = guard (pred.has "host");
        p = _: { ed.nixos = marked "p"; };
        take = a: { ed = a.other; };
        list = n: xs: {
          nixos = marked n;
          includes = xs;
        };
      in
      {
        expr = {
          beside =
            at
              [ "all" ]
              [
                (a: {
                  all.includes = [
                    a.r
                    "q"
                  ];
                })
              ];
          inAGuard =
            at
              [ "ed" ]
              [
                (a: {
                  ed = g (
                    list "g" [
                      a.r
                      "q"
                    ]
                  );
                })
              ];
          named =
            at
              [ "ed" ]
              [
                (a: { other = list "x" [ "r" ]; })
                (_: { other = g { nixos = marked "g"; }; })
                p
                take
              ];
          taken =
            at
              [ "ed" ]
              [
                (a: { other = list "x" [ a.r ]; })
                p
                take
              ];
          takenGuard =
            at
              [ "ed" ]
              [
                (a: { other = list "x" [ a.r ]; })
                (_: { other = g { nixos = marked "g"; }; })
                p
                take
              ];
          listOfTheGuard =
            at
              [ "ed" ]
              [
                (_: { other.nixos = marked "x"; })
                (a: { other = g (list "g" [ a.r ]); })
                p
                take
              ];
          chain =
            at
              [ "ed" ]
              [
                (a: { other = list "x" [ a.r ]; })
                (_: { mid.nixos = marked "m"; })
                (a: { mid = a.other; })
                p
                (a: { ed = a.mid; })
              ];
          what =
            at
              [ "all" ]
              [
                (a: {
                  all.includes = [
                    a.s
                    "last"
                  ];
                })
                (a: {
                  s = list "s" [
                    "q"
                    { nixos = marked "un"; }
                    a.r
                  ];
                })
                (_: { last.nixos = marked "l"; })
              ];
          # the list of a plain definition beside a guard is counted once, as the host's is
          besideAGuard =
            at
              [ "all" ]
              [
                (a: {
                  all.includes = [
                    "ed"
                    a.q
                  ];
                })
                (a: { ed = list "p" [ a.r ]; })
                (_: { ed = g { nixos = marked "g"; }; })
              ];
          anotherName =
            at
              [ "all" ]
              [
                (_: {
                  all.includes = [
                    "alias"
                    "q"
                  ];
                })
                (a: { alias = a.r; })
              ];
        };
        expected = {
          beside = [
            "r"
            "q"
          ];
          inAGuard = [
            "r"
            "q"
            "g"
          ];
          named = [
            "g"
            "x"
            "r"
            "p"
          ];
          taken = [
            "r"
            "x"
            "p"
          ];
          takenGuard = [
            "r"
            "g"
            "x"
            "p"
          ];
          listOfTheGuard = [
            "r"
            "g"
            "x"
            "p"
          ];
          chain = [
            "r"
            "x"
            "m"
            "p"
          ];
          what = [
            "r"
            "un"
            "s"
            "q"
            "l"
          ];
          besideAGuard = [
            "r"
            "q"
            "g"
            "p"
          ];
          anotherName = [
            "r"
            "q"
          ];
        };
      };
    # One aspect reached by name and by value is delivered once, as deep as the first way to it in the delivery order leads:
    # depth first through `a`, by value; breadth first from the list itself, by name. RED where either order looks for the
    # first way as the other does.
    test-the-first-way-to-an-element-gives-its-depth =
      let
        at =
          order:
          (runIn order
            [ "all" ]
            [
              {
                aspects.c.nixos = marked "c";
                aspects.z.nixos = marked "z";
              }
              {
                aspects.all.includes = [
                  "a"
                  "c"
                  "z"
                ];
              }
              ({ config, ... }: {
                aspects.a = {
                  nixos = marked "a";
                  includes = [ config.aspects.c ];
                };
              })
            ]
          ).box;
      in
      {
        expr = {
          depthFirst = at "preorder";
          breadthFirst = at "shortlex";
        };
        expected = {
          depthFirst = [
            "c"
            "z"
            "a"
          ];
          breadthFirst = [
            "z"
            "c"
            "a"
          ];
        };
      };
    # Listed twice, an aspect is delivered once, by value as by name, and at the first way's depth where the ways differ. nixpkgs
    # has it each time: `r r l`, `r c r l`, `r r c l`. Before, both stood where the name would.
    test-an-aspect-given-twice-is-delivered-once =
      let
        at =
          xs:
          (runWith
            [ "all" ]
            [
              {
                aspects.r.nixos = marked "r";
                aspects.l.nixos = marked "l";
              }
              ({ config, ... }: {
                aspects.c = {
                  nixos = marked "c";
                  includes = [ config.aspects.r ];
                };
                aspects.all.includes = xs config.aspects;
              })
            ]
          ).box;
      in
      {
        expr = {
          sameDepth = at (a: [
            a.r
            "l"
            a.r
          ]);
          shallowFirst = at (a: [
            a.r
            a.c
            "l"
          ]);
          deepFirst = at (a: [
            a.c
            "l"
          ]);
        };
        expected = {
          sameDepth = [
            "r"
            "l"
          ];
          shallowFirst = [
            "c"
            "r"
            "l"
          ];
          deepFirst = [
            "r"
            "c"
            "l"
          ];
        };
      };
    # AN ASPECT THAT IS ONLY ANOTHER ONE (`al = config.aspects.first;`) lies one import deeper than that one, as in nixpkgs, also
    # where it is taken in turn: under a condition, beside a guard, and with the aspects nested in it. RED before: `f` came
    # after what lies deeper than it, or before what does not.
    test-an-aspect-that-is-only-another-one-lies-deeper =
      let
        at =
          defs:
          (runWith [ "all" ] (
            [
              { aspects.q.nixos = marked "q"; }
              ({ config, ... }: {
                aspects.r = {
                  nixos = marked "r";
                  includes = [ config.aspects.q ];
                };
              })
            ]
            ++ map (f: { config, ... }: { aspects = f config.aspects; }) defs
          )).box;
        all = a: {
          all.includes = [
            "ed"
            a.r
          ];
        };
        first = _: { first.nixos = marked "f"; };
        al = a: { al = a.first; };
        take = a: { ed = a.al; };
        p = _: { ed.nixos = marked "p"; };
        g = name: _: { ${name} = guard (pred.has "host") { nixos = marked "g"; }; };
      in
      {
        expr = {
          listed = at [
            all
            first
            (a: { ed = a.first; })
          ];
          taken = at [
            all
            first
            al
            take
            p
          ];
          underACondition = at [
            all
            first
            al
            (a: { ed = genMerge.mkIf true a.al; })
            p
          ];
          besideAGuard = at [
            all
            first
            al
            take
            (g "ed")
          ];
          ofAGuard = at [
            all
            (g "first")
            first
            al
            take
            p
          ];
          itsNestedAspect = at [
            (a: {
              all.includes = [
                a.al.sub
                "al"
              ];
            })
            (_: {
              first = {
                nixos = marked "f";
                sub.nixos = marked "s";
              };
            })
            al
          ];
          # what the taken aspect brings is no name of the guard's own
          aPartBesideOnlyATakenAspect = at [
            (_: { all.includes = [ "ed" ]; })
            first
            (a: { ed = a.first; })
            (_: {
              ed = guard (pred.has "host") {
                nixos = marked "g";
                includes = [ { nixos = marked "u"; } ];
              };
            })
          ];
        };
        expected = {
          aPartBesideOnlyATakenAspect = [
            "f"
            "u"
            "g"
          ];
          besideAGuard = [
            "q"
            "f"
            "r"
            "g"
          ];
          itsNestedAspect = [
            "s"
            "f"
          ];
          listed = [
            "q"
            "r"
            "f"
          ];
          ofAGuard = [
            "q"
            "f"
            "g"
            "r"
            "p"
          ];
          taken = [
            "q"
            "f"
            "r"
            "p"
          ];
          underACondition = [
            "q"
            "f"
            "r"
            "p"
          ];
        };
      };
    # The nested aspect of a taken one is the taker's own there, one import deeper, and listed by value it lies one deeper still:
    # beside the taker too, whichever is listed first, and under another name of the taker (which lies one deeper itself).
    # RED before: refused, all but the first three.
    test-a-nested-aspect-of-a-taken-one =
      let
        read =
          own: listed:
          let
            v =
              (runWith
                [ "all" ]
                [
                  {
                    aspects.other = {
                      nixos = marked "o";
                      sub.nixos = marked "s";
                    };
                  }
                  { aspects.other.nixos = marked "g"; }
                  own
                  ({ config, ... }: { aspects.ed = config.aspects.other; })
                  ({ config, ... }: { aspects.alias = config.aspects.ed; })
                  ({ config, ... }: { aspects.all.includes = listed config.aspects; })
                ]
              ).box;
          in
          v;
        plain = {
          aspects.ed.nixos = marked "p";
        };
        both = {
          aspects.ed = {
            nixos = marked "p";
            sub.nixos = marked "t";
          };
        };
      in
      {
        expr = {
          onlyTheNested = read both (a: [ a.ed.sub ]);
          besideTheTaken = read both (a: [
            "other"
            a.ed.sub
          ]);
          takenAlone = read { } (a: [
            "ed"
            a.ed.sub
          ]);
          beside = read both (a: [
            "ed"
            a.ed.sub
          ]);
          first = read both (a: [
            a.ed.sub
            "ed"
          ]);
          sameOrder = read plain (a: [
            "ed"
            a.ed.sub
          ]);
          underAnotherName = read plain (a: [
            a.ed.sub
            "alias"
          ]);
        };
        expected = {
          onlyTheNested = [
            "s"
            "t"
          ];
          besideTheTaken = [
            "s"
            "t"
            "g"
            "o"
          ];
          takenAlone = [
            "s"
            "g"
            "o"
          ];
          beside = [
            "s"
            "t"
            "g"
            "o"
            "p"
          ];
          first = [
            "s"
            "g"
            "o"
            "t"
            "p"
          ];
          sameOrder = [
            "s"
            "g"
            "o"
            "p"
          ];
          underAnotherName = [
            "g"
            "o"
            "s"
            "p"
          ];
        };
      };
    # A guard that stands in the list of an aspect taken by value beside other definitions, as a context function does once it is
    # lowered: what it gives stands where it stands, one import deeper each time it is taken. RED before: `x cf p`, `x m cf p`,
    # `un x cf p` (main refuses all but `takenAlone`, which it orders `x cf`).
    test-a-context-function-a-taken-aspect-lists =
      let
        fires = n: guard (pred.has "host") { nixos = marked n; };
        take = from: { config, ... }: { aspects.ed = config.aspects.${from}; };
        other = {
          aspects.other = {
            nixos = marked "x";
            includes = [ (fires "cf") ];
          };
        };
        p.aspects.ed.nixos = marked "p";
      in
      {
        expr = builtins.mapAttrs (_: modules: (runWith [ "ed" ] modules).box) {
          takenAlone = [
            other
            (take "other")
          ];
          besideOwn = [
            other
            p
            (take "other")
          ];
          chain = [
            other
            { aspects.mid.nixos = marked "m"; }
            ({ config, ... }: { aspects.mid = config.aspects.other; })
            p
            (take "mid")
          ];
          inAnElement = [
            {
              aspects.other = {
                nixos = marked "x";
                includes = [
                  {
                    nixos = marked "un";
                    includes = [ (fires "cf") ];
                  }
                ];
              };
            }
            p
            (take "other")
          ];
        };
        expected = {
          takenAlone = [
            "cf"
            "x"
          ];
          besideOwn = [
            "cf"
            "x"
            "p"
          ];
          chain = [
            "cf"
            "x"
            "m"
            "p"
          ];
          inAnElement = [
            "cf"
            "un"
            "x"
            "p"
          ];
        };
      };
    # What a function gives may have a name, itself or in its list. It is published whole, as deep as an unnamed one stands, and
    # one deeper each time an aspect that lists the function is taken by value. RED before: `x p cf`, `x cf p`, `x p un cf`,
    # `x p cf` (main refuses `result`, `inItsList` and `withAList`, and orders `alone` as here before).
    test-a-named-result-of-a-context-function =
      let
        named = {
          name = "nm";
          nixos = marked "cf";
        };
        lists = body: {
          nixos = marked "x";
          includes = [ (guard (pred.has "host") body) ];
        };
        taken = body: [
          { aspects.other = lists body; }
          { aspects.ed.nixos = marked "p"; }
          ({ config, ... }: { aspects.ed = config.aspects.other; })
        ];
      in
      {
        expr = builtins.mapAttrs (_: modules: (runWith [ "ed" ] modules).box) {
          result = taken named;
          inItsList = taken { includes = [ named ]; };
          withAList = taken (named // { includes = [ { nixos = marked "un"; } ]; });
          alone = [
            { aspects.ed.nixos = marked "p"; }
            { aspects.ed = lists named; }
          ];
        };
        expected = {
          result = [
            "cf"
            "x"
            "p"
          ];
          inItsList = [
            "cf"
            "x"
            "p"
          ];
          withAList = [
            "un"
            "cf"
            "x"
            "p"
          ];
          alone = [
            "cf"
            "x"
            "p"
          ];
        };
      };
  };
}
