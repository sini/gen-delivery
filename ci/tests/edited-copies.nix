{
  aspects,
  doorOver,
  genDelivery,
  genMerge,
  ...
}:
let
  f = import ../cuts-fixture.nix {
    inherit
      aspects
      doorOver
      genDelivery
      genMerge
      ;
  };
  inherit (f)
    run
    m
    inc
    sort
    members
    marksOf
    try
    ;
  make =
    list:
    let
      a = result.values.aspects;
      result = run {
        keyed = false;
        scopes.h = [ "box" ];
        defs = [
          {
            role = m "old";
            added = m "added";
            left = inc [ (a.role // m "new") ];
            box = inc (list a);
          }
        ];
      };
    in
    result;
  added = a: a.role // inc [ a.added ];
  views =
    list:
    let
      r = make list;
      read =
        options:
        let
          p = r.projectWith options;
          terminal = genDelivery.realize { } { T = { modules, ... }: builtins.concatMap marksOf modules; } p;
        in
        [
          (sort (builtins.concatMap marksOf p.nodes.h.classes.T))
          (sort terminal.T.h)
        ];
    in
    [ (members r "h") ]
    ++
      builtins.concatMap
        (
          order:
          read { inherit order; }
          ++ read {
            inherit order;
            inherit (r) instances;
          }
        )
        [
          "shortlex"
          "preorder"
        ];
  all = names: builtins.genList (_: names) 9;
  refuse = list: try (views list);
  both = T: V: { inherit T V; };
  # `role` writes a function of the host at class `T`: the door leaves `{ }` there, and the marked function in the list.
  standing = standingIn { };
  standingIn =
    more: copy:
    let
      a = result.values.aspects;
      result = run {
        keyed = false;
        classes = [ "V" ];
        scopes.h = [ "box" ];
        placed.written = {
          writtenAtClassKey = "T";
          fn = { host, ... }: { marks = [ host ]; };
        };
        defs = [
          {
            role = {
              T = { };
              includes = [ result.door.nodes.written ];
            }
            // more;
            added = m "added";
            box = inc [ (copy a) ];
          }
        ];
      };
      at = class: try (sort (builtins.concatMap marksOf result.projected.nodes.h.classes.${class}));
    in
    both (at "T") (at "V");
  via = r: sort (builtins.concatMap marksOf r.projected.nodes.h.classes.T);
in
{
  flake.tests.edited-copies = {
    test-the-supplied-body-and-list-are-delivered = {
      expr = [
        (views (a: [ (a.role // m "new") ]))
        (views (a: [ (added a) ]))
      ];
      expected = [
        (all [ "new" ])
        (all [
          "added"
          "old"
        ])
      ];
    };
    test-first-written-body-is-independent-of-delivery-order = {
      expr = [
        (views (a: [
          a.left
          a.role
        ]))
        (views (a: [
          a.role
          a.left
        ]))
      ];
      expected = [
        (all [ "new" ])
        (all [ "old" ])
      ];
    };
    test-both-visible-pairs-refuse-and-an-alias-does-not = {
      expr = [
        (refuse (a: [
          a.role
          (added a)
        ]))
        (refuse (a: [
          (added a)
          a.role
        ]))
        (views (a: [
          a.role
          a.role
        ]))
      ];
      expected = [
        "REFUSED"
        "REFUSED"
        (all [ "old" ])
      ];
    };
    test-no-raw-class-function-escapes-an-edited-list = {
      expr = map (list: try (via (make list))) [
        (a: [ (a.role // { T = { host, ... }: { marks = [ host ]; }; }) ])
        (a: [ (a.left // inc [ (a.role // { T = { host, ... }: { marks = [ host ]; }; }) ]) ])
      ];
      expected = [
        "REFUSED"
        "REFUSED"
      ];
    };
    # Two packages with one output path are equal, and the node has the first, also in the list of an aspect included by value.
    test-equal-copies-in-a-copied-list-are-one =
      let
        package = includes: {
          name = "k";
          type = "derivation";
          outPath = "/k";
          T.marks = [ "k" ];
          inherit includes;
        };
        at =
          copy:
          let
            a = result.values.aspects;
            result = run {
              keyed = false;
              scopes.h = [ "box" ];
              defs = [
                {
                  role =
                    m "old"
                    // inc [
                      (package [ "x" ])
                      (package [ ({ name = "v"; } // m "v" // inc [ "y" ]) ])
                    ];
                  x = m "x";
                  y = m "y";
                  box = inc [ (copy a) ];
                }
              ];
            };
          in
          via result;
      in
      {
        expr = map at [
          (_: "role")
          (a: a.role)
          (a: a.role // m "new")
        ];
        expected = [
          [
            "k"
            "old"
            "x"
          ]
          [
            "k"
            "old"
            "x"
          ]
          [
            "k"
            "new"
            "x"
          ]
        ];
      };
    # A priority on a whole class of a copy ends at the copy, and one of its original at the original.
    test-a-forced-class-in-a-copy-ranks-nothing-beside-it =
      let
        force = name: { T = genMerge.mkForce { marks = [ name ]; }; };
        at =
          role: copy:
          let
            a = result.values.aspects;
            result = run {
              keyed = false;
              scopes.h = [ "box" ];
              defs = [
                {
                  inherit role;
                  other = m "other";
                  box = inc [
                    (copy a)
                    "other"
                  ];
                }
              ];
            };
          in
          [
            (via result)
            (sort (builtins.concatMap marksOf (result.projectWith { }).nodes.h.classes.T))
          ];
        both = [
          [
            "new"
            "other"
          ]
          [
            "new"
            "other"
          ]
        ];
      in
      {
        expr = [
          (at (m "old") (a: a.role // force "new"))
          (at (m "old") (
            a:
            a.role
            // {
              T = genMerge.mkMerge [
                (force "new").T
                (m "weak").T
              ];
            }
          ))
          (at (force "old") (a: a.role // m "new"))
        ];
        expected = [
          both
          both
          both
        ];
      };
    # Where a scope cuts, here or for a peer, a copy that visibly differs is refused if it is followed.
    test-a-scope-that-cuts-refuses-a-visible-copy-it-follows =
      let
        at =
          cuts: copy: scope:
          let
            a = result.values.aspects;
            result = run {
              keyed = false;
              inherit cuts;
              scopes = {
                h = [ "box" ];
                k = [ "other" ];
              };
              defs = [
                {
                  role = m "old";
                  added = m "added";
                  other = m "other";
                  box = inc [
                    (copy a)
                    "other"
                  ];
                }
              ];
            };
          in
          try (sort (builtins.concatMap marksOf result.projected.nodes.${scope}.classes.T));
      in
      {
        expr = [
          (at { h = [ "other" ]; } added "h")
          (at { k = [ "other" ]; } added "h")
          (at { h = [ "role" ]; } added "h")
          (at { h = [ "other" ]; } (a: a.role) "h")
          (at { h = [ "other" ]; } added "k")
        ];
        expected = [
          "REFUSED"
          "REFUSED"
          [ "other" ]
          [ "old" ]
          [ "other" ]
        ];
      };
    # A function written at a class key stands in the include list, marked with that key. The copy that keeps both has both; one
    # that parts them is refused where the class is asked, and nowhere else.
    test-a-class-function-and-its-class-are-kept-or-refused-together = {
      expr = map standing [
        (a: a.role)
        (a: a.role // { })
        (a: a.role // { includes = a.role.includes ++ [ a.added ]; })
        (
          a:
          a.role
          // {
            T.imports = [
              a.role.T
              (m "more").T
            ];
          }
        )
        (a: a.role // { V.marks = [ "v" ]; })
        (a: a.role // m "new")
        (a: a.role // inc [ a.added ])
        (a: a.role // inc [ ])
        (a: a.role // m "new" // inc [ a.added ])
      ];
      expected = [
        (both [ "h" ] [ ])
        (both [ "h" ] [ ])
        (both [ "added" "h" ] [ ])
        (both [ "h" "more" ] [ ])
        (both [ "h" ] [ "v" ])
        (both "REFUSED" [ ])
        (both "REFUSED" [ ])
        (both "REFUSED" [ ])
        (both [ "added" "new" ] [ ])
      ];
    };
    test-a-replaced-class-and-list-stay-unread-beside-a-class-function = {
      expr = [
        (standingIn { V = throw "a replaced class"; } (a: a.role // { V.marks = [ "v" ]; }))
        (standingIn { V = throw "a class nobody asked"; } (
          a: a.role // inc (a.role.includes ++ [ a.added ])
        )).T
        (standingIn { includes = throw "a replaced list"; } (a: a.role // m "new" // inc [ a.added ]))
      ];
      expected = [
        (both [ "h" ] [ "v" ])
        [
          "added"
          "h"
        ]
        (both [ "added" "new" ] [ ])
      ];
    };
    test-an-edit-at-a-different-key-stays-unread = {
      expr = views (a: [ (a.role // { description = throw "unread description"; }) ]);
      expected = all [ "old" ];
    };
  };
}
