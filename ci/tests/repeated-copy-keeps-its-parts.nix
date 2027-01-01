# A REPEATED NAMED COPY GIVES UP ITS CONTENT, NEVER ITS PARTS.
#
# A guard for each user holds a value with a `name`. At a host with three users, each instance holds an
# equal copy, and the host receives its content once. What the copy includes is another matter: a part
# for the user is ann's in one instance and bob's in another, and all are due. The host's kept copy leads
# to them. Where no part is lost, nothing changes: not the lines, not their order, not the record.
{
  aspects,
  genDelivery,
  genMerge,
  term,
  ...
}:
let
  inherit (aspects) guard pred;
  has = pred.has;
  marked = n: { T.marks = [ n ]; };
  user = term.readCtx "user" [ ];
  tape =
    includes:
    marked "tape"
    // {
      name = "tape";
      inherit includes;
    };
  cnf = {
    nodeKinds = {
      host = true;
      user = true;
    };
    keySemantics.T.category = "class";
  };
  src = n: "entity:${builtins.hashString "sha256" n}";
  users = [
    "ann"
    "bob"
    "eve"
  ];
  marksIn =
    m:
    if builtins.isAttrs m then
      (m.marks or [ ]) ++ builtins.concatMap marksIn (m.imports or [ ])
    else
      [ ];
  copies = guard (has "user") { includes = [ (tape [ "part" ]) ]; };
  names = [
    "n1"
    "n2"
    "n3"
    "n4"
    "n5"
  ];
  # What host `h` receives when it lists `g`.
  at = delivered "shortlex";
  delivered =
    order: g:
    let
      inherit
        (genMerge.evalModuleTree { } [
          ((aspects.mkAspectSchema cnf).mkAspectModule { })
          {
            aspects = {
              inherit g;
              ann = marked "ann";
              bob = marked "bob";
              eve = marked "eve";
              zz = guard (has "host") (marked "zz" // { includes = [ (tape [ "same" ]) ]; });
              aa = guard (has "host") (marked "aa" // { includes = [ (tape [ "same" ]) ]; });
              same = marked "same";
              n1 = copies;
              n2 = copies;
              n3 = copies;
              n4 = copies;
              n5 = copies;
              mm = marked "mm" // {
                includes = [ "aa" ];
              };
              part = guard (has "user") { includes = [ user ]; };
            };
          }
        ])
        config
        ;
      p = genDelivery.project {
        inherit order;
        selectNodes = _: { h.aspects = [ "g" ]; };
        instances =
          aspects.instancesFor cnf config.aspects
            {
              suppliers = {
                ${src "h"}.host = "h";
              }
              // builtins.listToAttrs (
                map (u: {
                  name = src u;
                  value.user = u;
                }) users
              );
              containment = {
                h = {
                  parent = null;
                  key = "host";
                  identity = src "h";
                  marked = false;
                  bindings = { };
                };
              }
              // builtins.listToAttrs (
                map (u: {
                  name = u;
                  value = {
                    parent = "h";
                    key = "user";
                    identity = src u;
                    marked = false;
                    bindings = { };
                  };
                }) users
              );
              cuts = { };
            }
            {
              h = {
                members = [ (aspects.graphFacts cnf config.aspects).nodeIdOf.g ];
                sources.host = src "h";
              };
            };
      } cnf config;
      items = builtins.attrValues p.occurrenceGraph.h.items;
      sorted = builtins.sort builtins.lessThan;
    in
    {
      node = sorted (builtins.concatMap marksIn p.nodes.h.classes.T);
      # the same through the published record: what its items carry
      record = sorted (builtins.concatMap (i: marksIn (i.entry.T or { })) items);
      ids = builtins.length p.nodes.h.elementIds.T;
      # the lines as delivered, unsorted
      lines = builtins.concatMap marksIn p.nodes.h.classes.T;
      # how many items each delivered `tape` leads to
      tapeLeadsTo = map (i: builtins.length i.successors) (
        builtins.filter (i: builtins.elem "tape" (marksIn (i.entry.T or { }))) items
      );
      # how many plain ids stand on more than one item of the record
      repeated = builtins.length (
        builtins.filter (is: builtins.length is > 1) (
          builtins.attrValues (
            builtins.groupBy (i: i.eid) (builtins.filter (i: builtins.isString i.eid) items)
          )
        )
      );
    };
  both = marks: {
    node = marks;
    record = marks;
    ids = builtins.length marks;
    repeated = 0;
  };
  unordered =
    r:
    removeAttrs r [
      "lines"
      "tapeLeadsTo"
    ];
  orders = g: {
    shortlex = (delivered "shortlex" g).lines;
    preorder = (delivered "preorder" g).lines;
  };
in
{
  # The part arrives for ann, bob and eve: directly in the copy, in unnamed content inside it, and in
  # a named value inside it. RED where a repeated copy is dropped with its parts: one user's arrives,
  # with no message.
  flake.tests.repeated-copy-keeps-its-parts.test-every-users-part-arrives = {
    expr = builtins.mapAttrs (_: unordered) {
      direct = at (guard (has "user") { includes = [ (tape [ "part" ]) ]; });
      unnamed = at (
        guard (has "user") { includes = [ (tape [ (marked "lit" // { includes = [ "part" ]; }) ]) ]; }
      );
      named = at (
        guard (has "user") {
          includes = [
            (tape [
              (
                marked "reel"
                // {
                  name = "reel";
                  includes = [ "part" ];
                }
              )
            ])
          ];
        }
      );
    };
    expected = {
      direct = both [
        "ann"
        "bob"
        "eve"
        "tape"
      ];
      unnamed = both [
        "ann"
        "bob"
        "eve"
        "lit"
        "tape"
      ];
      named = both [
        "ann"
        "bob"
        "eve"
        "reel"
        "tape"
      ];
    };
  };

  # CONTROL: nothing arrives twice. What the copies hold alike comes once: their content, a part that
  # is the same for every user, and a copy written twice in one instance.
  flake.tests.repeated-copy-keeps-its-parts.test-nothing-arrives-twice = {
    expr = builtins.mapAttrs (_: unordered) {
      content = at (guard (has "user") { includes = [ (tape [ (marked "lit") ]) ]; });
      samePart = at (guard (has "user") { includes = [ (tape [ "ann" ]) ]; });
      twiceInOne = at (
        guard (has "host") {
          includes = [
            (tape [ "part" ])
            (tape [ "part" ])
          ];
        }
      );
    };
    expected = {
      content = both [
        "lit"
        "tape"
      ];
      samePart = both [
        "ann"
        "tape"
      ];
      twiceInOne = both [
        "ann"
        "bob"
        "eve"
        "tape"
      ];
    };
  };

  # ORDER, unsorted. `zz` and `aa` hold one named copy each and nothing is lost, so the content stands
  # at the first place that leads to it, whichever copy is kept, in both orders of the list.
  flake.tests.repeated-copy-keeps-its-parts.test-the-order-stays = {
    expr = {
      zzFirst = orders (
        marked "g"
        // {
          includes = [
            "zz"
            "mm"
          ];
        }
      );
      mmFirst = orders (
        marked "g"
        // {
          includes = [
            "mm"
            "zz"
          ];
        }
      );
    };
    expected = {
      mmFirst = {
        preorder = [
          "g"
          "mm"
          "aa"
          "tape"
          "same"
          "zz"
        ];
        shortlex = [
          "g"
          "mm"
          "zz"
          "aa"
          "tape"
          "same"
        ];
      };
      zzFirst = {
        preorder = [
          "g"
          "zz"
          "tape"
          "same"
          "mm"
          "aa"
        ];
        shortlex = [
          "g"
          "zz"
          "mm"
          "tape"
          "aa"
          "same"
        ];
      };
    };
  };

  # The parts of all copies stand in the order of their users, whichever copy is kept. An instance id
  # decides which one that is, so the same program runs under five declared names. RED where the kept
  # copy's own part comes first.
  flake.tests.repeated-copy-keeps-its-parts.test-parts-stand-in-user-order = {
    expr = map (n: orders (marked "g" // { includes = [ n ]; })) names;
    expected = map (_: {
      shortlex = [
        "g"
        "tape"
      ]
      ++ users;
      preorder = [
        "g"
        "tape"
      ]
      ++ users;
    }) names;
  };

  # Each instance includes the copy and the part itself, so every user's part arrives without the copy. The kept
  # copy leads to all three all the same, as each copy written does: what another way brings is not asked, since that
  # can depend on a comparison of another name's copies. RED where it leads to its own user's part alone.
  flake.tests.repeated-copy-keeps-its-parts.test-a-copy-leads-to-a-part-that-arrives-another-way-too = {
    expr =
      let
        r = at (
          guard (has "user") {
            includes = [
              (tape [ "part" ])
              "part"
            ];
          }
        );
      in
      {
        inherit (r) node tapeLeadsTo;
      };
    expected = {
      node = [
        "ann"
        "bob"
        "eve"
        "tape"
      ];
      tapeLeadsTo = [ 3 ];
    };
  };
}
