# A GUARD PLACED AT A STATIC INCLUDE POSITION is delivered through its instances (den-hoag-42j86):
# gen-aspects publishes it as an anonymous parametric node with a site edge from its host, its
# relation mints it per tuple, and `project` delivers it through `reaches`, as a named guard. `box`
# supplies `host`, `bare` supplies none; the coordinate set is declared, so `bare` declines it.
#
# Each cell reads REALIZED marks (the list merge reverses module order, so a value reads
# last-delivered first, a guard's content in the place it is written in). RED for every target cell (gen-aspects before 42j86): `project` refuses the
# site as sealed.
{
  genDelivery,
  aspects,
  genMerge,
  ...
}:
let
  t = genMerge.types;
  inherit (aspects) guard pred;
  cnfOpen.keySemantics.nixos.category = "class";
  cnf = cnfOpen // {
    nodeKinds = {
      host = true;
      user = true;
    };
  };
  marked = n: { nixos.marks = [ n ]; };
  hg = n: guard (pred.has "host") (marked n);
  src = n: "entity:${builtins.hashString "sha256" n}";
  run =
    {
      c ? cnf,
      members,
      mods,
    }:
    let
      values =
        (genMerge.evalModuleTree { } (
          [
            ((aspects.mkAspectSchema c).mkAspectModule { })
            {
              options.hosts = genMerge.mkOption {
                type = t.attrsOf t.raw;
                default = { };
              };
            }
          ]
          ++ mods
          ++ [
            {
              hosts.box.aspects = members;
              hosts.bare.aspects = members;
            }
          ]
        )).config;
      instances =
        aspects.instancesFor c values.aspects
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
      p = genDelivery.project {
        selectNodes = v: v.hosts;
        inherit instances;
      } c values;
      marksOf =
        n:
        (genMerge.evalModuleTree { } (
          [ { freeformType = t.lazyAttrsOf t.anything; } ] ++ (p.nodes.${n}.classes.nixos or [ ])
        )).config.marks or [ ];
    in
    {
      box = marksOf "box";
      bare = marksOf "bare";
      vertices = builtins.length (builtins.attrNames instances.vertices);
    };
  delivered = r: { inherit (r) box bare; };
  # A two-member host (den-hoag-42j86 subset): `a` contains users `u1` and `u2`; `memPlaced` is a vertex
  # bound to `u1` that includes the plain `Pplaced`, which holds a placed `{ host, user }` guard; `P2`
  # puts one more plain hop between them.
  twoUserRun =
    members:
    let
      cnf = {
        keySemantics.nixos.category = "class";
        nodeKinds = {
          host = true;
          user = true;
        };
      };
      hu = aspects.pred.all [
        (aspects.pred.has "host")
        (aspects.pred.has "user")
      ];
      only1 = aspects.pred.all [
        (aspects.pred.has "user")
        (aspects.pred.eq [ "user" ] "v-u1")
      ];
      mk = n: { nixos.marks = [ n ]; };
      src = n: "entity:${builtins.hashString "sha256" n}";
      rec0 = parent: key: x: {
        inherit parent key;
        identity = src x;
        marked = false;
        bindings = { };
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
            aspects.Pplaced = mk "Pplaced" // {
              includes = [ (aspects.guard hu (mk "Qplaced")) ];
            };
            aspects.P2 = mk "P2" // {
              includes = [ "Pplaced" ];
            };
            aspects.D = mk "D" // {
              includes = [ "Pplaced" ];
            };
            aspects.memPlaced = aspects.guard only1 (mk "memPlaced" // { includes = [ "Pplaced" ]; });
            aspects.memPlaced2 = aspects.guard only1 (mk "memPlaced2" // { includes = [ "P2" ]; });
            hosts.n.aspects = members;
          }
        ]).config;
      instances =
        aspects.instancesFor cnf values.aspects
          {
            suppliers = {
              ${src "a"}.host = "v-a";
              ${src "u1"}.user = "v-u1";
              ${src "u2"}.user = "v-u2";
            };
            containment = {
              a = rec0 null "host" "a";
              u1 = rec0 "a" "user" "u1";
              u2 = rec0 "a" "user" "u2";
            };
          }
          {
            n = {
              inherit members;
              sources.host = src "a";
            };
          };
      p = genDelivery.project {
        selectNodes = v: v.hosts;
        inherit instances;
      } cnf values;
    in
    (genMerge.evalModuleTree { } (
      [ { freeformType = genMerge.types.lazyAttrsOf genMerge.types.anything; } ]
      ++ (p.nodes.n.classes.nixos or [ ])
    )).config.marks or [ ];
  onA = [
    {
      aspects.a = marked "a" // {
        includes = [ (hg "g") ];
      };
    }
  ];
in
{
  flake.tests.placed-guard = {
    # The real case at a two-member host: a placed `{ host, user }` guard reached through the node's OWN
    # static closure is delivered once per user, alone or beside a bound path to the same aspect, in
    # either member order
    # (den-hoag-42j86 subset). The bound-only path refuses (tests-error.nix).
    test-a-placed-guard-on-the-node-closure-is-delivered-per-user = {
      expr = {
        unbound = twoUserRun [ "Pplaced" ];
        mixed = twoUserRun [
          "Pplaced"
          "memPlaced"
        ];
        # the member SET decides, never its order (gate C2)
        mixedRev = twoUserRun [
          "memPlaced"
          "Pplaced"
        ];
        diamond = twoUserRun [
          "D"
          "memPlaced"
        ];
        diamondRev = twoUserRun [
          "memPlaced"
          "D"
        ];
      };
      expected = {
        unbound = [
          "Qplaced"
          "Qplaced"
          "Pplaced"
        ];
        mixed = [
          "Qplaced"
          "Qplaced"
          "memPlaced"
          "Pplaced"
        ];
        mixedRev = [
          "Qplaced"
          "Qplaced"
          "Pplaced"
          "memPlaced"
        ];
        diamond = [
          "Qplaced"
          "Qplaced"
          "Pplaced"
          "memPlaced"
          "D"
        ];
        diamondRev = [
          "Qplaced"
          "Qplaced"
          "Pplaced"
          "D"
          "memPlaced"
        ];
      };
    };
    # A1 (and G9e, re-subjected from the sealed refusal): the placed guard is delivered at `box`,
    # declined at `bare`. CONTROL: a node that does not reach `a` receives only its own member.
    test-a-placed-guard-is-delivered-per-instance = {
      expr = {
        reached = delivered (run {
          members = [ "a" ];
          mods = onA;
        });
        unreached =
          (run {
            members = [ "c" ];
            mods = onA ++ [ { aspects.c = marked "c"; } ];
          }).box;
      };
      expected = {
        reached = {
          box = [
            "g"
            "a"
          ];
          bare = [ "a" ];
        };
        unreached = [ "c" ];
      };
    };
    # A3: one let-bound guard written twice in `a` and once in `b` is three declarations, three deliveries.
    # CONTROL: a content literal written twice is two (8hlo3 Q1).
    test-repeated-placements-are-each-delivered =
      let
        g = hg "g";
        l = marked "c";
      in
      {
        expr = {
          repeated =
            (run {
              members = [
                "a"
                "b"
              ];
              mods = [
                {
                  aspects.a = marked "a" // {
                    includes = [
                      g
                      g
                    ];
                  };
                  aspects.b = marked "b" // {
                    includes = [ g ];
                  };
                }
              ];
            }).box;
          contentRepeated =
            (run {
              members = [ "a" ];
              mods = [
                {
                  aspects.a = marked "a" // {
                    includes = [
                      l
                      l
                    ];
                  };
                }
              ];
            }).box;
        };
        expected = {
          repeated = [
            "g"
            "g"
            "g"
            "b"
            "a"
          ];
          contentRepeated = [
            "c"
            "c"
            "a"
          ];
        };
      };
    # A4 / A5: an aspect reached twice (directly and through `b`), and a diamond, deliver the placed guard once.
    test-a-placed-guard-is-delivered-once-across-reaches = {
      expr = {
        dedup =
          (run {
            members = [
              "a"
              "b"
            ];
            mods = [
              {
                aspects.a = marked "a" // {
                  includes = [ (hg "g") ];
                };
                aspects.b = marked "b" // {
                  includes = [ "a" ];
                };
              }
            ];
          }).box;
        diamond =
          (run {
            members = [ "top" ];
            mods = [
              {
                aspects.top = marked "top" // {
                  includes = [
                    "l"
                    "r"
                  ];
                };
                aspects.l = marked "l" // {
                  includes = [ "s" ];
                };
                aspects.r = marked "r" // {
                  includes = [ "s" ];
                };
                aspects.s = marked "s" // {
                  includes = [ (hg "g") ];
                };
              }
            ];
          }).box;
      };
      expected = {
        dedup = [
          "g"
          "b"
          "a"
        ];
        diamond = [
          "g"
          "s"
          "r"
          "l"
          "top"
        ];
      };
    };
    # A6: two declarations at one tuple are two instances, distinct bodies or one term.
    test-two-placed-declarations-at-one-tuple-are-two-instances =
      let
        two =
          ga: gb:
          run {
            members = [
              "a"
              "b"
            ];
            mods = [
              {
                aspects.a = marked "a" // {
                  includes = [ (hg ga) ];
                };
                aspects.b = marked "b" // {
                  includes = [ (hg gb) ];
                };
              }
            ];
          };
      in
      {
        expr = {
          collision = {
            inherit (two "ga" "gb") box vertices;
          };
          equalTerms = {
            inherit (two "g" "g") box vertices;
          };
        };
        expected = {
          collision = {
            box = [
              "gb"
              "ga"
              "b"
              "a"
            ];
            vertices = 2;
          };
          equalTerms = {
            box = [
              "g"
              "g"
              "b"
              "a"
            ];
            vertices = 2;
          };
        };
      };
    # A8 (laziness): an unreached placed guard's throwing body is never forced; a reached one's class
    # leaf is forced only where the condition holds (`bare` declines it).
    test-a-placed-guard-body-is-forced-only-where-delivered = {
      expr = {
        unreachedWhole = delivered (run {
          members = [ "a" ];
          mods = [
            {
              aspects.a = marked "a";
              aspects.u = marked "u" // {
                includes = [ (guard (pred.has "host") (throw "BODY-FORCED")) ];
              };
            }
          ];
        });
        unreachedLeaf = delivered (run {
          members = [ "a" ];
          mods = [
            {
              aspects.a = marked "a";
              aspects.u = marked "u" // {
                includes = [ (guard (pred.has "host") { nixos.marks = throw "BODY-FORCED"; }) ];
              };
            }
          ];
        });
        reachedBare =
          (run {
            members = [ "a" ];
            mods = [
              {
                aspects.a = marked "a" // {
                  includes = [ (guard (pred.has "host") { nixos.marks = throw "BODY-FORCED"; }) ];
                };
              }
            ];
          }).bare;
      };
      expected = {
        unreachedWhole = {
          box = [ "a" ];
          bare = [ "a" ];
        };
        unreachedLeaf = {
          box = [ "a" ];
          bare = [ "a" ];
        };
        reachedBare = [ "a" ];
      };
    };
    # A10 (G5): a by-value include of a NAMED guard is an edge to it, delivered once; a body edit with
    # the field set unchanged is design §4's declared residue (it resolves to `n`). RED (a second
    # anonymous node): box `[ a n n ]`.
    test-a-named-guard-by-value-is-delivered-once =
      let
        byValue =
          edit:
          delivered (run {
            members = [
              "a"
              "n"
            ];
            mods = [
              (
                { config, ... }:
                {
                  aspects.a = marked "a" // {
                    includes = [ (edit config.aspects) ];
                  };
                  aspects.n = hg "n";
                  aspects.m = hg "EDITED";
                }
              )
            ];
          });
      in
      {
        expr = {
          named = byValue (a: a.n);
          bodyEdit = byValue (
            a:
            a.n
            // {
              inherit (a.m)
                body
                condition
                __served
                __nested
                ;
            }
          );
        };
        expected = {
          named = {
            box = [
              "n"
              "a"
            ];
            bare = [ "a" ];
          };
          bodyEdit = {
            box = [
              "n"
              "a"
            ];
            bare = [ "a" ];
          };
        };
      };
    # A11: a placed guard's VALUE copied to a second include position is re-declared there.
    test-a-copied-placed-guard-is-redeclared = {
      expr =
        (run {
          members = [
            "a"
            "b"
          ];
          mods = [
            (
              { config, ... }:
              {
                aspects.a = marked "a" // {
                  includes = [ (hg "g") ];
                };
                aspects.b = marked "b" // {
                  includes = [ (builtins.head config.aspects.a.includes) ];
                };
              }
            )
          ];
        }).box;
      expected = [
        "g"
        "g"
        "b"
        "a"
      ];
    };
    # A14: a placed guard inside anonymous content; a placed guard whose body includes a named node
    # and content.
    test-nested-placed-guards-are-delivered = {
      expr = {
        nestedInContent =
          (run {
            members = [ "a" ];
            mods = [
              {
                aspects.a = marked "a" // {
                  includes = [
                    {
                      nixos.marks = [ "i" ];
                      includes = [ (hg "g") ];
                    }
                  ];
                };
              }
            ];
          }).box;
        bodyIncludes =
          (run {
            members = [ "a" ];
            mods = [
              {
                aspects.a = marked "a" // {
                  includes = [
                    (guard (pred.has "host") {
                      nixos.marks = [ "g" ];
                      includes = [
                        "z"
                        { nixos.marks = [ "gi" ]; }
                      ];
                    })
                  ];
                };
                aspects.z = marked "z";
              }
            ];
          }).box;
      };
      expected = {
        nestedInContent = [
          "g"
          "i"
          "a"
        ];
        bodyIncludes = [
          "gi"
          "z"
          "g"
          "a"
        ];
      };
    };
    # A13 CONTROLS: the named and content routes deliver as before.
    test-named-and-content-routes-are-unchanged = {
      expr = {
        named = delivered (run {
          members = [ "a" ];
          mods = [
            {
              aspects.a = marked "a" // {
                includes = [ "n" ];
              };
              aspects.n = hg "n";
            }
          ];
        });
        content = delivered (run {
          members = [ "a" ];
          mods = [
            {
              aspects.a = marked "a" // {
                includes = [
                  { nixos.marks = [ "c" ]; }
                  "z"
                ];
              };
              aspects.z = marked "z";
            }
          ];
        });
      };
      expected = {
        named = {
          box = [
            "n"
            "a"
          ];
          bare = [ "a" ];
        };
        content = {
          box = [
            "z"
            "c"
            "a"
          ];
          bare = [
            "z"
            "c"
            "a"
          ];
        };
      };
    };
  };
}
