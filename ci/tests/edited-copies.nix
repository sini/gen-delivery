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
    words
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
    # A property on a whole class of a copy is the copy's alone, and one of its original is the original's: what they give is what
    # a declared aspect gives, and another aspect at the same receiver keeps its own. Beside its original the first body counts.
    test-a-property-on-a-whole-class-of-a-copy-ends-at-the-copy =
      let
        inherit (genMerge)
          mkBefore
          mkDefault
          mkForce
          mkIf
          mkMerge
          ;
        new = (m "new").T;
        weak = (m "weak").T;
        written = {
          force = mkForce new;
          default = mkDefault new;
          condition = mkIf true (mkForce new);
          merge = mkMerge [ new ];
          mergeForce = mkMerge [
            (mkForce new)
            weak
          ];
          mergeImports = mkMerge [
            { imports = [ new ]; }
            (mkDefault weak)
          ];
          before = mkBefore new;
        };
        at =
          role: list:
          let
            a = result.values.aspects;
            result = run {
              keyed = false;
              scopes.h = [ "box" ];
              defs = [
                {
                  inherit role;
                  other = m "other";
                  box = inc (list a);
                }
              ];
            };
            rooted = via result;
            plain = sort (builtins.concatMap marksOf (result.projectWith { }).nodes.h.classes.T);
          in
          words (if rooted == plain then rooted else { inherit rooted plain; });
        old = m "old";
        copies = T: [
          (at old (a: [
            (a.role // { inherit T; })
            a.other
          ]))
          (at old (a: [
            (a.role // { inherit T; })
            a.role
            a.other
          ]))
          (at old (a: [
            a.role
            (a.role // { inherit T; })
            a.other
          ]))
          (at { inherit T; } (a: [
            (a.role // old)
            a.other
          ]))
          (at { inherit T; } (a: [
            a.role
            a.other
          ]))
        ];
      in
      {
        expr = builtins.mapAttrs (_: copies) written // {
          off = copies (mkMerge [ (mkIf false new) ]);
        };
        expected =
          builtins.mapAttrs (_: _: [
            "new other"
            "new other"
            "old other"
            "old other"
            "new other"
          ]) written
          // {
            off = [
              "other"
              "other"
              "old other"
              "old other"
              "other"
            ];
          };
      };
    # The members' order says which body an aspect has where a copy and its original are both in reach, and nothing else. A
    # peer that is refused is asked nothing.
    test-nodes-with-one-member-set-keep-their-own-order =
      let
        result = run {
          scopes = {
            a = [
              "left"
              "role"
              "other"
            ];
            b = [
              "role"
              "left"
              "other"
            ];
            c = [
              "other"
              "left"
              "role"
            ];
            d = [
              "clash"
              "role"
            ];
            # in name order the copy of `mid`, and the copies in it, would come first
            e = [
              "r"
              "a"
            ];
          };
          keyed = false;
          defs = [
            {
              role = m "old";
              other = m "other";
              left = inc [ (result.values.aspects.role // m "new") ];
              clash = inc [ (added result.values.aspects) ];
              added = m "added";
              mid = m "mid" // inc [ "role" ];
              a = inc [
                (
                  result.values.aspects.mid
                  // inc [ (result.values.aspects.role // inc (throw "a copy that is never followed")) ]
                )
              ];
              r = inc [
                "mid"
                "role"
              ];
            }
          ];
        };
        inherit (result.projectWith { }) nodes;
      in
      {
        expr = map (h: words (try (sort (builtins.concatMap marksOf nodes.${h}.classes.T)))) [
          "a"
          "b"
          "c"
          "d"
          "e"
        ];
        expected = [
          "new other"
          "old other"
          "new other"
          "REFUSED"
          "mid old"
        ];
      };
    # An include by value asks the list it came from and no other, whatever that list holds: an aspect that nobody reaches stays
    # unread.
    test-an-include-by-value-opens-no-other-list =
      let
        at =
          listed: box:
          let
            a = result.values.aspects;
            result = run {
              keyed = false;
              scopes.h = [ "box" ];
              defs = [
                {
                  role = m "old" // inc listed;
                  leaf = m "leaf";
                  unreached.T = throw "an unreached class";
                  unreached.includes = throw "an unreached list";
                  box = inc (box a);
                }
              ];
            };
          in
          words (try (via result));
        boxes = [
          (_: [ "role" ])
          (a: [ a.role ])
          (a: [ (a.role // m "new") ])
          (a: [
            a.role
            (a.role // m "new")
          ])
        ];
      in
      {
        expr = map (listed: map (at listed) boxes) [
          [ ({ name = "n"; } // m "named") ]
          [ (m "plain") ]
          [ ({ name = "n"; } // m "named" // inc [ "leaf" ]) ]
        ];
        expected = [
          [
            "named old"
            "named old"
            "named new"
            "named old"
          ]
          [
            "old plain"
            "old plain"
            "new plain"
            "old plain"
          ]
          [
            "leaf named old"
            "leaf named old"
            "leaf named new"
            "leaf named old"
          ]
        ];
      };
    # The elements of the original's list are the copy's to move, to leave out, to repeat and to change, with a relation and
    # without one. Each is known by where it was written, so none is taken for what stands at its place in the original; and a
    # value that the copy changed is another one than the value that the original, or a third aspect, has.
    test-a-copy-arranges-the-elements-of-its-list =
      let
        named = name: includes: { inherit name; } // m name // inc includes;
        kinds = {
          named = [
            (named "n" [ "leaf" ])
            (named "o" [ ])
          ];
          unnamed = [
            (m "n" // inc [ "leaf" ])
            (m "o")
          ];
        };
        at =
          members: listed: arrange:
          let
            a = result.values.aspects;
            result = run {
              keyed = false;
              scopes.h = members;
              defs = [
                {
                  role = m "old" // inc listed;
                  other = m "other" // inc listed;
                  leaf = m "leaf";
                  extra = m "extra";
                  box = inc [ (a.role // inc (arrange a.role.includes)) ];
                }
              ];
            };
            rooted = try (via result);
            plain = try (sort (builtins.concatMap marksOf (result.projectWith { }).nodes.h.classes.T));
          in
          words (if rooted == plain then rooted else { inherit rooted plain; });
        head = builtins.head;
        last = l: builtins.elemAt l 1;
        q = map (e: e // m "q");
        ways = [
          (l: [ "extra" ] ++ l)
          (l: [
            (last l)
            (head l)
          ])
          builtins.tail
          (l: [
            (head l)
            "extra"
            (last l)
          ])
          q
          (
            l:
            [
              "extra"
              (last l)
            ]
            ++ q [ (head l) ]
          )
          (map (e: e // inc [ "extra" ]))
          (map (e: e // { T = genMerge.mkForce { marks = [ "q" ]; }; }))
          (l: l ++ l)
          (map (e: e // { T = { host, ... }: { marks = [ host ]; }; }))
          # one element twice, each with a list of its own, and an element in the list of its own copy
          (l: [
            (head l)
            (head l // inc [ "extra" ])
          ])
          (l: [ (head l // inc [ (head l) ]) ])
          # content written anew, one level down
          (map (e: e // inc (e.includes ++ [ (m "z") ])))
          (map (e: e // inc (e.includes ++ [ ({ host, ... }: m "z") ])))
        ];
      in
      {
        expr = builtins.mapAttrs (_: listed: {
          alone = map (at [ "box" ] listed) ways;
          beside = map (at [ "other" "box" ] listed) [
            (l: [
              (last l)
              (head l)
            ])
            q
          ];
        }) kinds;
        expected =
          let
            alone = twice: [
              "extra leaf n o old"
              "leaf n o old"
              "o old"
              "extra leaf n o old"
              "leaf old q q"
              "extra leaf o old q"
              "extra n o old"
              "leaf old q q"
              twice
              "REFUSED"
              "extra leaf n n old"
              "leaf n n old"
              "REFUSED"
              "REFUSED"
            ];
          in
          {
            named = {
              alone = alone "leaf n o old";
              beside = [
                "leaf n o old other"
                "leaf n o old other q q"
              ];
            };
            unnamed = {
              alone = alone "leaf n n o o old";
              beside = [
                "leaf n n o o old other"
                "leaf n o old other q q"
              ];
            };
          };
      };
    # What the copy leaves out is not read, whatever the copy keeps beside it, as it was or changed.
    test-what-a-copy-leaves-out-stays-unread =
      let
        named = name: { inherit name; } // m name;
        unread = throw "an element that the copy leaves out";
        at =
          first: second: keep:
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
                      first
                      second
                    ];
                  box = inc [ (a.role // inc [ (keep (builtins.elemAt a.role.includes 1)) ]) ];
                }
              ];
            };
          in
          words (try (via result));
      in
      {
        expr =
          builtins.concatMap
            (
              first:
              builtins.concatMap
                (
                  second:
                  map (at first second) [
                    (e: e)
                    (e: e // m "new")
                  ]
                )
                [
                  (named "kept")
                  (m "kept")
                ]
            )
            [
              {
                name = "gone";
                T = unread;
              }
              { T = unread; }
              (named "gone" // { includes = unread; })
              (named "gone" // inc [ unread ])
            ];
        expected = builtins.concatLists (
          builtins.genList (_: [
            "kept old"
            "new old"
          ]) 8
        );
      };
    # An element that another aspect's list holds is found there, at the top of the copy's list and in the list of an element.
    # The other aspect keeps its own.
    test-a-copy-takes-an-element-of-another-aspects-list =
      let
        at =
          value: change: place: members:
          let
            a = result.values.aspects;
            result = run {
              keyed = false;
              scopes.h = members;
              defs = [
                {
                  leaf = m "leaf";
                  two = m "two" // inc [ (value // inc [ "leaf" ]) ];
                  role = m "old" // inc [ (m "n" // inc [ "leaf" ]) ];
                  box = inc [ (a.role // inc (place (change (builtins.head a.two.includes)) a.role.includes)) ];
                }
              ];
            };
            plain = sort (builtins.concatMap marksOf (result.projectWith { }).nodes.h.classes.T);
          in
          map (marks: words (try marks)) [
            (via result)
            plain
          ];
        places = [
          (e: l: l ++ [ e ])
          (e: l: [ (builtins.head l // inc [ e ]) ])
        ];
        rows = map (
          value:
          builtins.concatMap
            (
              change:
              builtins.concatMap (
                place:
                map (at value change place) [
                  [ "box" ]
                  [
                    "box"
                    "two"
                  ]
                ]
              ) places
            )
            [
              (e: e)
              (e: e // m "q")
            ]
        );
        twice = map (text: [
          text
          text
        ]);
        edited = [
          "leaf n old q"
          "leaf n old q two z"
          "leaf n old q"
          "leaf n old q two z"
        ];
      in
      {
        expr = rows [
          ({ name = "z"; } // m "z")
          (m "z")
        ];
        expected = [
          (twice (
            [
              "leaf n old z"
              "leaf n old two z"
              "leaf n old z"
              "leaf n old two z"
            ]
            ++ edited
          ))
          (twice (
            [
              "leaf n old z"
              "leaf n old two z z"
              "leaf n old z"
              "leaf n old two z z"
            ]
            ++ edited
          ))
        ];
      };
    # A function that the copy takes from another aspect's list is the one declaration that stands there, so a host that
    # reaches both has it once, and nothing outside what it reaches is asked for it.
    test-a-copy-shares-a-function-with-the-aspect-that-wrote-it =
      let
        at =
          members:
          let
            a = result.values.aspects;
            result = run {
              keyed = false;
              scopes.h = members;
              placed.written = { host, ... }: m host;
              defs = [
                {
                  two = m "two" // inc [ result.door.nodes.written ];
                  role = m "old" // inc [ (m "n") ];
                  unreached.includes = throw "an unreached list";
                  box = inc [ (a.role // inc [ (builtins.head a.two.includes) ]) ];
                }
              ];
            };
          in
          words (try (via result));
      in
      {
        expr = map at [
          [ "box" ]
          [
            "box"
            "two"
          ]
          [
            "two"
            "box"
          ]
        ];
        expected = [
          "h old"
          "h old two"
          "h old two"
        ];
      };
    # A second aspect that is an edited copy of a guard, or of a guard beside plain definitions: what the edit says would be
    # lost, so it is refused, whether the guard holds or not. One that says nothing, and a definition beside it, are served.
    test-an-edit-of-a-guarded-aspect-is-refused-or-beside-it =
      let
        at =
          holds: beside: edit:
          let
            has = aspects.pred.has "host";
            guarded = aspects.guard (if holds then has else aspects.pred.not has) (m "held");
            result = run {
              keyed = false;
              classes = [ "V" ];
              scopes.h = [ "edited" ];
              defs = [
                {
                  guarded =
                    if beside then
                      genMerge.mkMerge [
                        guarded
                        (m "plain")
                      ]
                    else
                      guarded;
                }
                { edited = edit result.values.aspects.guarded; }
              ];
            };
          in
          words (try (via result));
        edits = [
          (e: e // m "new")
          (e: e // { V.marks = [ "new" ]; })
          (e: e // inc [ "guarded" ])
          (e: e // inc (e.includes or [ ]))
          (
            e:
            genMerge.mkMerge [
              e
              (m "new")
            ]
          )
        ];
      in
      {
        expr =
          map
            (
              holds:
              map (beside: map (at holds beside) edits) [
                false
                true
              ]
            )
            [
              true
              false
            ];
        expected = [
          [
            [
              "REFUSED"
              "REFUSED"
              "REFUSED"
              "held"
              "held new"
            ]
            [
              "REFUSED"
              "REFUSED"
              "REFUSED"
              "held plain"
              "held new plain"
            ]
          ]
          [
            [
              "REFUSED"
              "REFUSED"
              "REFUSED"
              ""
              "new"
            ]
            [
              "REFUSED"
              "REFUSED"
              "REFUSED"
              "plain"
              "new plain"
            ]
          ]
        ];
      };
    # Of two copies that functions of functions lead to, the first as it is written counts. The ids of the functions say nothing
    # of it, so each pair of names is read in both orders.
    test-the-first-written-copy-counts-behind-functions =
      let
        at =
          suffix: members:
          let
            a = result.values.aspects;
            to = mark: { host, ... }: inc [ (a.shared // m mark) ];
            via = name: { host, ... }: inc [ name ];
            result = run {
              keyed = false;
              scopes.h = map (name: "${name}${suffix}") members;
              fns = {
                "second-left${suffix}" = to "left";
                "second-right${suffix}" = to "right";
                "left${suffix}" = via "second-left${suffix}";
                "right${suffix}" = via "second-right${suffix}";
              };
              defs = [ { shared = m "shared"; } ];
            };
          in
          words (try (sort (builtins.concatMap marksOf result.projected.nodes.h.classes.T)));
      in
      {
        expr =
          map
            (suffix: [
              (at suffix [
                "left"
                "right"
              ])
              (at suffix [
                "right"
                "left"
              ])
            ])
            [
              ""
              "-a"
              "-b"
              "-c"
            ];
        expected = builtins.genList (_: [
          "left"
          "right"
        ]) 4;
      };
    # A function in the list has no fields, so an edit of one would be lost. One that says nothing is none.
    test-an-edit-of-a-function-in-a-copied-list-is-refused =
      let
        at =
          arrange:
          let
            a = result.values.aspects;
            result = run {
              keyed = false;
              scopes.h = [ "box" ];
              placed.written = { host, ... }: m host;
              defs = [
                {
                  role = m "old" // inc [ result.door.nodes.written ];
                  extra = m "extra";
                  box = inc [ (a.role // inc (arrange a.role.includes)) ];
                }
              ];
            };
          in
          words (try (via result));
      in
      {
        expr = map at [
          (l: [ "extra" ] ++ l)
          (map (e: e // m "q"))
          (map (e: e // inc (e.includes or [ ])))
          (map (e: e // { T = e.T or { }; }))
          (map (e: e // inc [ "extra" ]))
        ];
        expected = [
          "extra h old"
          "REFUSED"
          "h old"
          "h old"
          "REFUSED"
        ];
      };
    # A function that the copy repeats is the one that the original wrote, so nothing outside the two is asked for it. One in
    # the original of a value is found where that stands in the value's own copy.
    test-a-copied-list-repeats-its-function =
      let
        at =
          listed: arrange:
          let
            a = result.values.aspects;
            result = run {
              keyed = false;
              scopes.h = [ "box" ];
              placed.written = { host, ... }: m host;
              defs = [
                {
                  role = m "old" // inc (listed result.door.nodes.written);
                  unreached.includes = throw "an unreached list";
                  box = inc [ (a.role // inc (arrange a.role.includes)) ];
                }
              ];
            };
          in
          words (try (via result));
        named = name: includes: { inherit name; } // m name // inc includes;
        head = builtins.head;
      in
      {
        expr = [
          (at (f: [ f ]) (l: l ++ l))
          (at (f: [ (named "n" [ (named "o" [ f ]) ]) ]) (l: [
            (
              head l
              // inc [
                (head (head l).includes // inc ((head (head l).includes).includes ++ [ (head l) ]))
              ]
            )
          ]))
        ];
        expected = [
          "h old"
          "h n n o o old"
        ];
      };
    # What an aspect module writes is in the value that is copied: a class written anew replaces it, a list written anew leaves
    # out what the module listed, and a module's forced class ends at the aspect and at its copy. Each reader has its own.
    test-a-module-that-writes-into-the-copied-aspect =
      let
        at =
          written: copy:
          let
            a = result.values.aspects;
            result = run {
              keyed = false;
              scopes = {
                h = [
                  "role"
                  "other"
                ];
                k = [ "box" ];
              };
              modules = [ ({ name, ... }: { config = genMerge.mkIf (name == "role") written; }) ];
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
            read =
              node: words (try (sort (builtins.concatMap marksOf result.projected.nodes.${node}.classes.T)));
          in
          [
            (read "h")
            (read "k")
          ];
        rows =
          written:
          map (at written) [
            (a: a.role)
            (a: a.role // m "new")
            (a: a.role // inc [ a.added ])
            (a: a.role // inc (a.role.includes ++ [ a.added ]))
          ];
      in
      {
        expr = {
          class = rows (m "mod");
          list = rows (inc [ "added" ]);
          forced = rows { T = genMerge.mkForce { marks = [ "mod" ]; }; };
        };
        expected = {
          class = [
            [
              "mod old other"
              "mod old other"
            ]
            [
              "mod old other"
              "new other"
            ]
            [
              "mod old other"
              "added mod old other"
            ]
            [
              "mod old other"
              "added mod old other"
            ]
          ];
          list = [
            [
              "added old other"
              "added old other"
            ]
            [
              "added old other"
              "added new other"
            ]
            [
              "added old other"
              "added old other"
            ]
            [
              "added old other"
              "added old other"
            ]
          ];
          forced = [
            [
              "mod other"
              "mod other"
            ]
            [
              "mod other"
              "new other"
            ]
            [
              "mod other"
              "added mod other"
            ]
            [
              "mod other"
              "added mod other"
            ]
          ];
        };
      };
    # A node that lists no member, or does not say, has nothing, beside nodes that share their facts.
    test-a-node-without-members-has-nothing =
      let
        result = run {
          keyed = false;
          scopes.h = [
            "role"
            "other"
          ];
          defs = [
            {
              role = m "old";
              other = m "other";
            }
          ];
        };
        inherit
          (result.projectWith {
            selectNodes = _: {
              silent = { };
              none.aspects = [ ];
              two.aspects = [
                "other"
                "role"
              ];
            };
          })
          nodes
          ;
      in
      {
        expr = builtins.mapAttrs (_: n: words (sort (builtins.concatMap marksOf n.classes.T))) nodes;
        expected = {
          silent = "";
          none = "";
          two = "old other";
        };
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
    # A copy whose class alone is edited gives the edit where something is cut, as it does where nothing is.
    test-a-class-edit-is-delivered-where-something-is-cut =
      let
        at =
          {
            cuts ? { },
            keyed ? false,
            list ? (
              a: [
                (a.role // m "new")
                a.other
              ]
            ),
          }:
          let
            a = result.values.aspects;
            result = run {
              inherit cuts keyed;
              scopes = {
                h = [ "box" ];
                k = [ "other" ];
              };
              defs = [
                {
                  role = m "old" // inc [ "below" ];
                  below = m "below";
                  other = m "other";
                  unreached = inc (throw "an unreached list");
                  box = inc (list a);
                  force = inc [ (a.role // { T = genMerge.mkForce { marks = [ "forced" ]; }; }) ];
                }
              ];
            };
          in
          words (try (sort (builtins.concatMap marksOf result.projected.nodes.h.classes.T)));
      in
      {
        expr = [
          (at { cuts.h = [ "other" ]; })
          (at { cuts.k = [ "other" ]; })
          (at { cuts.h = [ "below" ]; })
          (at { cuts.h = [ "role" ]; })
          (at { cuts.h.role = [ "below" ]; })
          (at { keyed = true; })
          (at {
            cuts.h = [ "below" ];
            list = _: [
              "force"
              "other"
            ];
          })
          (at {
            cuts.h = [ "below" ];
            list = a: [
              "role"
              (a.role // m "new")
            ];
          })
        ];
        expected = [
          "below new"
          "below new other"
          "new other"
          "other"
          "new other"
          "below new other"
          "forced other"
          "old"
        ];
      };
    # A function written in the list of another is at its place among the copies too, where something is cut as where nothing
    # is: each program is read without a cut, and with one at the host or at the user that stops nothing of it.
    test-a-copy-behind-functions-in-place-is-the-same-under-a-cut =
      let
        at =
          program:
          let
            read =
              cuts:
              let
                a = result.values.aspects;
                result = run {
                  inherit cuts;
                  keyed = false;
                  scopes = {
                    h = [ "box" ];
                    ann = {
                      members = [ "box" ];
                      user = "ann";
                      host = "h";
                    };
                  };
                  fns = {
                    source = { host, ... }: inc [ "role" ];
                    copy = { host, ... }: inc [ (a.role // m "later") ];
                    userSource = { user, ... }: inc [ "role" ];
                  }
                  // (program a).fns or { };
                  defs = [
                    (
                      {
                        role = m "old";
                        added = m "added";
                        spare = m "spare";
                      }
                      // (program a).defs or { }
                    )
                  ];
                };
              in
              words (try (sort (builtins.concatMap marksOf result.projected.nodes.ann.classes.T)));
          in
          map read [
            { }
            { h = [ "spare" ]; }
            { ann = [ "spare" ]; }
          ];
        new = a: a.role // m "new";
        box = list: a: { fns.box = { host, ... }: inc (list a); };
        long = 60;
      in
      {
        expr = map at [
          (box (a: [ ({ user, ... }: inc [ (new a) ]) ]))
          (box (a: [
            ({ user, ... }: inc [ (new a) ])
            "source"
          ]))
          (box (a: [
            "source"
            ({ user, ... }: inc [ (new a) ])
          ]))
          (box (_: [
            ({ user, ... }: inc [ "role" ])
            "copy"
          ]))
          (box (a: [
            ({ user, ... }: inc [ (new a) ])
            "userSource"
            ({ user, ... }: inc [ (a.role // m "second") ])
          ]))
          # one inside the other, three deep, and one of the host inside one of the user
          (box (a: [
            ({ user, ... }: inc [ ({ host, user, ... }: inc [ (new a) ]) ])
            "source"
          ]))
          (a: {
            fns.box =
              { user, ... }:
              inc [
                ({ host, ... }: inc [ (new a) ])
                "source"
              ];
          })
          # a long chain leads to the copy
          (a: {
            fns.box =
              { host, ... }:
              inc [
                ({ user, ... }: inc [ "link-0" ])
                "source"
              ];
            defs = builtins.listToAttrs (
              builtins.genList (i: {
                name = "link-${toString i}";
                value = inc [ (if i + 1 == long then new a else "link-${toString (i + 1)}") ];
              }) long
            );
          })
          # an edit of more than a class is refused where something is cut
          (box (a: [ ({ user, ... }: inc [ (a.role // inc [ "added" ]) ]) ]))
        ];
        expected =
          map (mark: builtins.genList (_: mark) 3) [
            "new"
            "new"
            "old"
            "old"
            "new"
            "new"
            "new"
            "new"
          ]
          ++ [
            [
              "added old"
              "REFUSED"
              "REFUSED"
            ]
          ];
      };
    # A reading without `instances` sees an edit of class values alone where a cut key is declared, as a reading with
    # `instances` does and as both do without the key, and refuses what is wrong in such an edit. RED: the first reading gives
    # "below old" for each edit of a class, the wrong ones included. A visible edit is refused beside the key in both. A tree
    # that cuts by the key (`used`) is refused without `instances`, which say what is cut.
    # `misspeltClass` and `orphan` are served WITHOUT the key: that is the open hole den-hoag-e12sv, a misspelling in an edit
    # that nobody names, and no promise. Who repairs it writes "REFUSED" there.
    test-a-class-edit-is-seen-without-instances-beside-a-declared-cut-key =
      let
        read =
          {
            edit,
            own ? { },
          }:
          let
            at =
              keyed:
              let
                a = result.values.aspects;
                result = run {
                  inherit keyed;
                  scopes.h = [ "box" ];
                  defs = [
                    {
                      role = m "old" // inc [ "below" ];
                      below = m "below";
                      added = m "added";
                      box = inc [ (a.role // edit) ] // (if keyed then own else { });
                    }
                  ];
                };
                of = p: words (try (sort (builtins.concatMap marksOf p.nodes.h.classes.T)));
              in
              {
                without = of (result.projectWith { });
                "with" = of result.projected;
              };
          in
          {
            key = at true;
            noKey = at false;
          };
      in
      {
        expr = builtins.mapAttrs (_: read) {
          none.edit = { };
          class.edit = m "new";
          forced.edit.T = genMerge.mkForce { marks = [ "new" ]; };
          misspeltOption.edit.T.mraks = [ "new" ];
          wrongType.edit.T.marks = 5;
          misspeltClass.edit = m "new" // {
            Tt.marks = [ "new" ];
          };
          orphan.edit = m "new" // {
            part.foo = 5;
          };
          list.edit = inc [ "added" ];
          used = {
            edit = m "new";
            own.without = [ "below" ];
          };
        };
        expected = {
          none = {
            key = {
              without = "below old";
              "with" = "below old";
            };
            noKey = {
              without = "below old";
              "with" = "below old";
            };
          };
          class = {
            key = {
              without = "below new";
              "with" = "below new";
            };
            noKey = {
              without = "below new";
              "with" = "below new";
            };
          };
          forced = {
            key = {
              without = "below new";
              "with" = "below new";
            };
            noKey = {
              without = "below new";
              "with" = "below new";
            };
          };
          misspeltOption = {
            key = {
              without = "REFUSED";
              "with" = "REFUSED";
            };
            noKey = {
              without = "REFUSED";
              "with" = "REFUSED";
            };
          };
          wrongType = {
            key = {
              without = "REFUSED";
              "with" = "REFUSED";
            };
            noKey = {
              without = "REFUSED";
              "with" = "REFUSED";
            };
          };
          misspeltClass = {
            key = {
              without = "REFUSED";
              "with" = "REFUSED";
            };
            noKey = {
              without = "below new";
              "with" = "below new";
            };
          };
          orphan = {
            key = {
              without = "REFUSED";
              "with" = "REFUSED";
            };
            noKey = {
              without = "below new";
              "with" = "below new";
            };
          };
          list = {
            key = {
              without = "REFUSED";
              "with" = "REFUSED";
            };
            noKey = {
              without = "added old";
              "with" = "added old";
            };
          };
          used = {
            key = {
              without = "REFUSED";
              "with" = "new";
            };
            noKey = {
              without = "below new";
              "with" = "below new";
            };
          };
        };
      };
    # A copy takes the list of its source along, edited or not, and what is no aspect there is refused as it is in a declared
    # aspect, whichever class is asked. RED: a class that the copy has nothing for is empty and nothing is said: `V`, and `T` too where
    # the source has no class of its own or the copy takes it away. The text: `a-wrong-element-in-a-copy`, ci/tests-error.nix.
    test-a-wrong-element-in-the-list-of-a-copy-is-refused =
      let
        at =
          own: element: copy: keyed:
          let
            a = result.values.aspects;
            result = run {
              inherit keyed;
              classes = [ "V" ];
              scopes.h = [ "box" ];
              defs = [
                {
                  role = own // inc [ element ];
                  below = m "below";
                  box = inc [ (copy a.role) ];
                }
              ];
            };
            of = p: class: words (try (sort (builtins.concatMap marksOf p.nodes.h.classes.${class} or [ ])));
          in
          map
            (p: [
              (of p "T")
              (of p "V")
            ])
            [
              (result.projectWith { })
              result.projected
            ];
        readOf =
          own: element:
          builtins.mapAttrs
            (_: copy: {
              key = at own element copy true;
              noKey = at own element copy false;
            })
            {
              byValue = role: role;
              edited = role: role // m "new";
              without = role: role // { T = null; };
            };
        every = v: {
          key = [
            v
            v
          ];
          noKey = [
            v
            v
          ];
        };
        refused = every [
          "REFUSED"
          "REFUSED"
        ];
        # the wrong element stands alone: its source has no class of its own
        alone = readOf { };
        beside = readOf (m "old");
      in
      {
        expr = {
          alone = {
            right = alone "below";
            number = alone 5;
            list = alone [ "below" ];
          };
          beside = {
            right = beside "below";
            number = beside 5;
            list = beside [ "below" ];
          };
        };
        expected = {
          alone = {
            right = {
              byValue = every [
                "below"
                ""
              ];
              edited = every [
                "below new"
                ""
              ];
              without = every [
                "below"
                ""
              ];
            };
            number = {
              byValue = refused;
              edited = refused;
              without = refused;
            };
            list = {
              byValue = refused;
              edited = refused;
              without = refused;
            };
          };
          beside = {
            right = {
              byValue = every [
                "below old"
                ""
              ];
              edited = every [
                "below new"
                ""
              ];
              without = every [
                "below"
                ""
              ];
            };
            number = {
              byValue = refused;
              edited = refused;
              without = refused;
            };
            list = {
              byValue = refused;
              edited = refused;
              without = refused;
            };
          };
        };
      };
    # Beside a declared cut key a visible edit of a copy is refused, whichever class is asked and whatever else the node has.
    # RED: without `instances`, where the list is taken away and nothing else gives the class, it is empty and nothing is said.
    # Without the key each edit is delivered; that the misspelt class is served there is the open hole den-hoag-e12sv, and no
    # promise. The text: `a-visible-edit-beside-a-cut-key`, ci/tests-error.nix.
    test-a-visible-edit-beside-a-cut-key-is-refused-whichever-class-is-asked =
      let
        read =
          edit:
          let
            at =
              keyed: own:
              let
                a = result.values.aspects;
                result = run {
                  inherit keyed;
                  classes = [ "V" ];
                  scopes.h = [ "box" ];
                  defs = [
                    {
                      pack = inc [ "below" ];
                      below = m "below";
                      added = m "added";
                      box = own // inc [ (a.pack // edit) ];
                    }
                  ];
                };
                of = p: class: words (try (sort (builtins.concatMap marksOf (p.nodes.h.classes.${class} or [ ]))));
                both = class: {
                  without = of (result.projectWith { }) class;
                  "with" = of result.projected class;
                };
                T = both "T";
                V = both "V";
              in
              # the two readings agree, or both are shown
              map (r: if r.without == r."with" then r.without else r) [
                T
                V
              ];
          in
          {
            key = at true { };
            keyBesideOwn = at true (m "own");
            noKey = at false { };
            noKeyBesideOwn = at false (m "own");
          };
      in
      {
        expr = builtins.mapAttrs (_: read) {
          none = { };
          class = m "new";
          listGone = inc [ ];
          listGoneAndMisspelt = inc [ ] // {
            Tt.marks = [ "x" ];
          };
          listGoneAndClass = inc [ ] // m "new";
          listReplaced = inc [ "added" ];
          listLonger = inc [
            "below"
            "added"
          ];
          nestedAdded.part = m "part";
          misspelt.Tt.marks = [ "x" ];
        };
        expected = {
          none = {
            key = [
              "below"
              ""
            ];
            keyBesideOwn = [
              "below own"
              ""
            ];
            noKey = [
              "below"
              ""
            ];
            noKeyBesideOwn = [
              "below own"
              ""
            ];
          };
          class = {
            key = [
              "below new"
              ""
            ];
            keyBesideOwn = [
              "below new own"
              ""
            ];
            noKey = [
              "below new"
              ""
            ];
            noKeyBesideOwn = [
              "below new own"
              ""
            ];
          };
          listGone = {
            key = [
              "REFUSED"
              "REFUSED"
            ];
            keyBesideOwn = [
              "REFUSED"
              "REFUSED"
            ];
            noKey = [
              ""
              ""
            ];
            noKeyBesideOwn = [
              "own"
              ""
            ];
          };
          listGoneAndMisspelt = {
            key = [
              "REFUSED"
              "REFUSED"
            ];
            keyBesideOwn = [
              "REFUSED"
              "REFUSED"
            ];
            noKey = [
              ""
              ""
            ];
            noKeyBesideOwn = [
              "own"
              ""
            ];
          };
          listGoneAndClass = {
            key = [
              "REFUSED"
              "REFUSED"
            ];
            keyBesideOwn = [
              "REFUSED"
              "REFUSED"
            ];
            noKey = [
              "new"
              ""
            ];
            noKeyBesideOwn = [
              "new own"
              ""
            ];
          };
          listReplaced = {
            key = [
              "REFUSED"
              "REFUSED"
            ];
            keyBesideOwn = [
              "REFUSED"
              "REFUSED"
            ];
            noKey = [
              "added"
              ""
            ];
            noKeyBesideOwn = [
              "added own"
              ""
            ];
          };
          listLonger = {
            key = [
              "REFUSED"
              "REFUSED"
            ];
            keyBesideOwn = [
              "REFUSED"
              "REFUSED"
            ];
            noKey = [
              "added below"
              ""
            ];
            noKeyBesideOwn = [
              "added below own"
              ""
            ];
          };
          nestedAdded = {
            key = [
              "REFUSED"
              "REFUSED"
            ];
            keyBesideOwn = [
              "REFUSED"
              "REFUSED"
            ];
            noKey = [
              "below"
              ""
            ];
            noKeyBesideOwn = [
              "below own"
              ""
            ];
          };
          misspelt = {
            key = [
              "REFUSED"
              "REFUSED"
            ];
            keyBesideOwn = [
              "REFUSED"
              "REFUSED"
            ];
            noKey = [
              "below"
              ""
            ];
            noKeyBesideOwn = [
              "below own"
              ""
            ];
          };
        };
      };
    # What is misspelt behind a function in place, under `closedKeys` and without them. In the function's own body it is refused
    # under a cut as it is without one; in a copy it is a visible edit, refused where something is cut.
    test-a-misspelling-behind-a-function-in-place-is-refused-under-a-cut =
      let
        read =
          closed: body: cuts:
          let
            a = result.values.aspects;
            result = run {
              inherit closed cuts;
              keyed = false;
              scopes = {
                h = [ "box" ];
                ann = {
                  members = [ "box" ];
                  user = "ann";
                  host = "h";
                };
              };
              fns.box = { host, ... }: inc [ ({ user, ... }: body a) ];
              defs = [
                {
                  role = m "old";
                  spare = m "spare";
                }
              ];
            };
          in
          words (try (sort (builtins.concatMap marksOf result.projected.nodes.ann.classes.T)));
        cut = [
          { h = [ "spare" ]; }
          { ann = [ "spare" ]; }
        ];
        wrong = [
          { Tt.marks = [ "x" ]; }
          { includs = [ "role" ]; }
          { part.Tt.marks = [ "x" ]; }
        ];
      in
      {
        expr = {
          right = map (read true (_: m "own")) ([ { } ] ++ cut);
          body = map (edit: map (read true (_: m "own" // edit)) ([ { } ] ++ cut)) wrong;
          copy =
            map (closed: map (edit: map (read closed (a: inc [ (a.role // m "new" // edit) ])) cut) wrong)
              [
                true
                false
              ];
        };
        expected = {
          right = [
            "own"
            "own"
            "own"
          ];
          body = builtins.genList (_: [
            "REFUSED"
            "REFUSED"
            "REFUSED"
          ]) 3;
          copy = builtins.genList (
            _:
            builtins.genList (_: [
              "REFUSED"
              "REFUSED"
            ]) 3
          ) 2;
        };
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
        (a: removeAttrs a.role [ "T" ])
        (a: removeAttrs a.role [ "includes" ])
        (
          a:
          removeAttrs a.role [
            "T"
            "includes"
          ]
        )
        (a: removeAttrs a.role [ "T" ] // { inherit (a.role) T; })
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
        (both "REFUSED" [ ])
        (both "REFUSED" [ ])
        (both [ ] [ ])
        (both [ "h" ] [ ])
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
