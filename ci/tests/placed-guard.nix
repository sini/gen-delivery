# A GUARD PLACED AT A STATIC INCLUDE POSITION is delivered through its instances (den-hoag-42j86):
# gen-aspects publishes it as an anonymous parametric node with a site edge from its host, its
# relation mints it per tuple, and `project` delivers it through `reaches`, as a named guard. `box`
# supplies `host`, `bare` supplies none; the coordinate set is declared, so `bare` declines it.
#
# Each cell reads REALIZED marks (the list merge reverses module order, so a value reads
# last-delivered first). RED for every target cell (gen-aspects before 42j86): `project` refuses the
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
            "a"
            "g"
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
            "b"
            "a"
            "g"
            "g"
            "g"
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
          "b"
          "a"
          "g"
        ];
        diamond = [
          "s"
          "r"
          "l"
          "top"
          "g"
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
              "b"
              "a"
              "gb"
              "ga"
            ];
            vertices = 2;
          };
          equalTerms = {
            box = [
              "b"
              "a"
              "g"
              "g"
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
              "a"
              "n"
            ];
            bare = [ "a" ];
          };
          bodyEdit = {
            box = [
              "a"
              "n"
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
        "b"
        "a"
        "g"
        "g"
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
          "i"
          "a"
          "g"
        ];
        bodyIncludes = [
          "z"
          "a"
          "gi"
          "g"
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
            "a"
            "n"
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
