# THE BINDING-RECORDS FIXTURE: one host, its users, and values (`env`) that the host and some of the users set. Shared by the
# value cells (`tests/binding-records.nix`) and the cost cells (`tests-process-cells.nix`). Every part is written as data.
{
  genDelivery,
  aspects,
  genMerge,
  term,
}:
let
  inherit (aspects) guard pred;
  inherit (pred) has;
  all = pred.all or pred.allOf;
  read = k: term.readCtx k [ ];
  src = kind: n: "${kind}:${builtins.hashString "sha256" "${kind}/${n}"}";
  listed =
    f: xs:
    builtins.listToAttrs (
      map (x: {
        name = x;
        value = f x;
      }) xs
    );
  cnf = {
    nodeKinds = {
      host = true;
      user = true;
      env = false;
    };
    keySemantics.T.category = "class";
    keySemantics.S.category = "class";
  };
  marked = n: {
    T.marks = [ n ];
    S.marks = [ "s-${n}" ];
  };
  holds = xs: { includes = xs; };
  # what a module carries, through the imports a delivered value may hold
  marksIn =
    m:
    if builtins.isAttrs m then (m.marks or [ ]) ++ builtins.concatMap marksIn (m.imports or [ ]) else [ ];
in
rec {
  inherit
    cnf
    guard
    has
    all
    read
    marked
    holds
    marksIn
    ;
  # a function of the user that takes the user's `env`, a part of the host, a part that reads `env`
  captures = guard (all [ (has "user") (has "env") ]);
  ofHost = guard (has "host");
  # its line is the value it was given: the value itself carries the mark
  shows = guard (has "env") {
    T = read "env";
    S = read "env";
  };
  valued = e: {
    name = e;
    marks = [ e ];
  };
  # `users`: the users of host `h`; `own`: who sets an `env` of its own; `hostSets`: whether the host does
  run =
    {
      users,
      own ? [ ],
      tree,
      members ? [ "g" ],
      isolated ? [ ],
      hostSets ? true,
    }:
    let
      inherit
        (genMerge.evalModuleTree { } (
          [ ((aspects.mkAspectSchema cnf).mkAspectModule { }) ]
          ++ map (t: { aspects = t; }) (if builtins.isList tree then tree else [ tree ])
        ))
        config
        ;
      facts = aspects.graphFacts cnf config.aspects;
      sets = e: if e == "h" then hostSets else builtins.elem e own;
      binds = e: if sets e then { env = src "argument" e; } else { };
      # the nearest value on the way up
      near = e: if sets e then binds e else binds "h";
      entity = parent: key: e: {
        inherit parent key;
        identity = src "entity" e;
        marked = builtins.elem e isolated;
        bindings = binds e;
      };
      relation =
        aspects.instancesFor cnf config.aspects
          {
            suppliers =
              {
                ${src "entity" "h"}.host = "h";
              }
              // builtins.listToAttrs (
                map (u: {
                  name = src "entity" u;
                  value.user = valued u;
                }) users
                ++ map (e: {
                  name = src "argument" e;
                  value.env = valued e;
                }) ([ "h" ] ++ own)
              );
            containment = {
              h = entity null "host" "h";
            }
            // listed (entity "h" "user") users;
          }
          (
            {
              h = {
                members = map (m: facts.nodeIdOf.${m}) members;
                sources = {
                  host = src "entity" "h";
                }
                // near "h";
              };
            }
            // listed (u: {
              members = map (m: facts.nodeIdOf.${m}) members;
              sources = {
                host = src "entity" "h";
                user = src "entity" u;
              }
              // near u;
            }) users
          );
      nodes = listed (_: { aspects = members; }) ([ "h" ] ++ users);
      from =
        instances: genDelivery.project { inherit instances; selectNodes = _: nodes; } cnf config;
      projected = from relation;
      nameOf = builtins.listToAttrs (
        map (n: {
          name = facts.nodeIdOf.${n};
          value = n;
        }) (builtins.attrNames facts.nodeIdOf)
      );
      holder = builtins.listToAttrs (
        map (e: {
          name = src "argument" e;
          value = e;
        }) ([ "h" ] ++ users)
        ++ map (e: {
          name = src "entity" e;
          value = e;
        }) ([ "h" ] ++ users)
      );
      # a record as text: the part it is of, and whose values set it apart
      recordName =
        n: r:
        let
          e = relation.recordOf.${n}.${r} or { id = r; given = { }; };
          given = (e.given.selected or { }) // (e.given.told or { });
        in
        if r == null then
          "-"
        else
          "${nameOf.${builtins.head relation.instantiates.${e.id}} or "inline"}"
          + builtins.concatStringsSep "" (map (k: "+${k}=${holder.${given.${k}} or "?"}") (builtins.attrNames given));
    in
    rec {
      inherit relation projected from;
      linesOf = p: n: c: map marksIn (p.nodes.${n}.classes.${c} or [ ]);
      lines = linesOf projected "h" "T";
      # each line beside its records
      withRecords =
        p: n: c:
        let
          rs = p.recordIds.${n}.${c};
          ls = linesOf p n c;
        in
        if !(p ? recordIds) then
          "no records"
        else if builtins.length rs != builtins.length ls then
          "the lists differ in length"
        else
          builtins.genList (i: {
            line = builtins.elemAt ls i;
            records =
              let
                r = builtins.elemAt rs i;
              in
              if r == null then null else map (recordName n) r;
          }) (builtins.length ls);
      # whether the records, joined in their order, say what `arrives` says
      agree = relation ? recordsAt && builtins.all (
        n:
        builtins.all (
          id:
          let
            own' = r: (relation.recordOf.${n}.${r} or { id = r; }).id;
            once = xs: map (x: x.key) (builtins.genericClosure {
              startSet = map (key: { inherit key; }) xs;
              operator = _: [ ];
            });
            joined = builtins.zipAttrsWith (_: ls: once (map own' (builtins.concatLists ls))) (
              map (r: relation.nestedAt.${n}.${r}) relation.recordsAt.${n}.${id}
            );
          in
          builtins.intersectAttrs relation.arrives.${n}.${id} joined == relation.arrives.${n}.${id}
        ) (builtins.attrNames relation.recordsAt.${n})
      ) (builtins.attrNames relation.recordsAt);
      # one line of `ann`'s, moved to the host
      forwarded =
        select:
        (genDelivery.forward {
          routes.T.h = [
            {
              name = "one";
              producer = "p";
              site = "binding-records";
              order = [ 0 ];
              from = {
                class = "S";
                node = builtins.head users;
                inherit select;
              };
              recipe.importsAt = [ ];
            }
          ];
        } { T = { modules, ... }: builtins.concatMap marksIn modules; } projected).projected;
      first = {
        occurrence = {
          node = builtins.head users;
          class = "S";
          id = builtins.head projected.occurrenceIds.${builtins.head users}.S;
        };
      };
    };
  # ── THE COST SHAPES. n is the axis; every user has an own value. The value is the number of lines at the host. ──
  names = n: builtins.genList (i: "u${toString i}") n;
  numbered = p: n: builtins.genList (i: "${p}${toString i}") n;
  cost =
    axis: n:
    let
      users = names (
        {
          users = n;
          mixed = n;
        }
        .${axis} or 10
      );
      parts = numbered "x" (if axis == "parts" then n else 5);
      shared = numbered "s" 5;
      levels = numbered "c" (if axis == "depth" then n else 1);
      reading = listed (_: shows) parts;
      chain = builtins.listToAttrs (
        builtins.genList (i: {
          name = "c${toString i}";
          value = ofHost (
            marked "c${toString i}"
            // holds (
              if i + 1 < builtins.length levels then
                [ "c${toString (i + 1)}" ]
              else
                parts ++ (if axis == "mixed" then shared else [ ])
            )
          );
        }) (builtins.length levels)
      );
      r = run {
        inherit users;
        own = users;
        tree = {
          g = captures (holds [ "c0" ]);
          # held, so that each of them is walked, and read by no differing value
          z = ofHost (marked "z");
        }
        // chain
        // reading
        // listed (s: ofHost (marked s // holds [ "z" ])) shared;
      };
    in
    builtins.length r.projected.nodes.h.classes.T
    + builtins.length (builtins.filter (x: x == [ ]) r.projected.recordIds.h.T);
}
