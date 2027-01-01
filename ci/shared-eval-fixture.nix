# THE SHARED-EVALUATION FIXTURE — entities a and b (pin p1, delivery class T1)
# and c (pin p2, T2), their instance relation (`instancesFor`), and the desugared cold arm, shared by
# the `elementIds`, map × instances and parity cells in `tests/include-closure.nix`.
#
# Members: a `[ s e w nx ]`, b `[ s e w ]`, c `[ e w ]`. `s` reads the pin, so a and b reach one
# vertex; `e` reads the host, so each entity reaches its own, whose include names the entity's own
# aspect. `w` holds inline content and `nx` carries no class content. Every aspect carries
# `T.marks = [ "<its name>" ]`; the list merge reverses module order, so a value reads
# last-delivered first.
{
  genDelivery,
  aspects,
  genMerge,
  term,
}:
let
  t = genMerge.types;
  inherit (aspects) guard pred;
  cnf.keySemantics.T.category = "class";
  marked = n: { T.marks = [ n ]; };

  valuesOf =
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
  values = valuesOf [
    {
      aspects = {
        e = guard (pred.has "host") (
          marked "e"
          // {
            description = "e";
            includes = [ (term.readCtx "host" [ ]) ];
          }
        );
        s = guard (pred.has "pin") (marked "s" // { description = "s"; });
        w = marked "w" // {
          includes = [ { T.marks = [ "inl" ]; } ];
        };
        nx = {
          description = "nx";
          includes = [ "ha" ];
        };
        ha = marked "ha";
        hb = marked "hb";
        hc = marked "hc";
        # one sibling per user descendant, each carrying content
        fan = guard (pred.has "user") (
          marked "fan"
          // {
            includes = [ (term.readCtx "user" [ ]) ];
          }
        );
        uA = marked "uA";
        uB = marked "uB";
      };
      hosts = {
        a.aspects = [
          "s"
          "e"
          "w"
          "nx"
        ];
        b.aspects = [
          "s"
          "e"
          "w"
        ];
        c.aspects = [
          "e"
          "w"
        ];
        f.aspects = [ "fan" ];
      };
    }
  ];

  # A source is an identity (`<kind>:<64 hex>`), never the value it supplies.
  src = n: "entity:${builtins.hashString "sha256" n}";
  suppliers = {
    ${src "a"}.host = "ha";
    ${src "b"}.host = "hb";
    ${src "c"}.host = "hc";
    ${src "p1"}.pin = "p1";
    ${src "p2"}.pin = "p2";
    ${src "u1"}.user = "uA";
    ${src "u2"}.user = "uB";
    ${src "f"}.host = "hf";
  };
  # The entity graph's one-step containment: host f contains the users `fan` fans over.
  rec0 = parent: key: x: {
    inherit parent key;
    identity = src x;
    marked = false;
    bindings = { };
  };
  containment = {
    f = rec0 null "host" "f";
    u1 = rec0 "f" "user" "u1";
    u2 = rec0 "f" "user" "u2";
  };
  ent = n: pin: {
    members = values.hosts.${n}.aspects;
    sources = {
      host = src n;
      pin = src pin;
    };
  };
  scopes = {
    a = ent "a" "p1";
    b = ent "b" "p1";
    c = ent "c" "p2";
    f = {
      members = [ "fan" ];
      sources.host = src "f";
    };
  };
  relOf =
    v: sc:
    aspects.instancesFor cnf v.aspects {
      inherit suppliers;
      inherit containment;
      cuts = { };
    } sc;
  rel = relOf values scopes;
  dc = {
    a = "T1";
    b = "T1";
    c = "T2";
  };
  projectOf =
    v: instances: nodes:
    genDelivery.project {
      selectNodes = _: nodes;
      deliveryClasses = builtins.intersectAttrs nodes (builtins.mapAttrs (_: d: { T = d; }) dc);
      inherit instances;
    } cnf v;
  abc = builtins.intersectAttrs dc values.hosts;
  marksOf =
    mods:
    (genMerge.evalModuleTree { } ([ { freeformType = t.lazyAttrsOf t.anything; } ] ++ mods))
    .config.marks;
  shared = projectOf values rel abc;

  # Views the cells read beside the relation, each a defect a producer could ship.
  # `remint`: b's S under a fresh id carrying the same vertex (a per-entity re-mint).
  sA = builtins.head rel.reaches.a.s;
  remintId = "aspect-instance:remint-b";
  remint = rel // {
    byNode = rel.byNode // {
      b = rel.byNode.b // {
        vertices = rel.byNode.b.vertices // {
          ${remintId} = rel.byNode.a.vertices.${sA};
        };
        instantiates = rel.byNode.b.instantiates // {
          ${remintId} = [ "s" ];
        };
        sites = rel.byNode.b.sites // {
          ${remintId} = rel.byNode.a.sites.${sA};
        };
        reaches = rel.byNode.b.reaches // {
          s = [ remintId ];
        };
      };
    };
  };
  # Every entity reads a's E vertex.
  eOf = n: builtins.head rel.byNode.${n}.reaches.e;
  eA = eOf "a";
  merged = rel // {
    byNode = builtins.mapAttrs (
      _: row:
      row
      // {
        vertices = row.vertices // {
          ${eA} = rel.byNode.a.vertices.${eA};
        };
        instantiates = row.instantiates // {
          ${eA} = rel.byNode.a.instantiates.${eA};
        };
        sites = row.sites // {
          ${eA} = rel.byNode.a.sites.${eA};
        };
        reaches = row.reaches // {
          inherit (rel.byNode.a.reaches) e;
        };
      }
    ) rel.byNode;
  };
  # Every E vertex keeps its id and holds another entity's application.
  rotate = {
    a = "b";
    b = "c";
    c = "a";
  };
  rotated = rel // {
    byNode = builtins.mapAttrs (
      n: row:
      let
        next = rotate.${n};
      in
      row
      // {
        vertices = row.vertices // {
          ${eOf n} = rel.byNode.${next}.vertices.${eOf next};
        };
        sites = row.sites // {
          ${eOf n} = rel.byNode.${next}.sites.${eOf next};
        };
      }
    ) rel.byNode;
  };

  # The cold arm (design §4 cell 1): the registry desugared per entity. Each parametric P an entity
  # lists becomes the static `P-<entity>`, P applied to that entity's tuple through gen-aspects' own
  # application (`instanceOf`), named in P's place.
  facts = aspects.graphFacts cnf values.aspects;
  params = [
    "e"
    "s"
  ];
  applied =
    n: p:
    (aspects.instanceOf cnf { } {
      aspect = p;
      context = builtins.mapAttrs (k: s: suppliers.${s}.${k}) scopes.${n}.sources;
      sources = (scopes.${n}).sources;
    } (facts.nodeData.${p})).entry;
  coldValues = valuesOf [
    {
      aspects =
        values.aspects
        // builtins.listToAttrs (
          builtins.concatMap (
            n:
            map (p: {
              name = "${p}-${n}";
              value = applied n p;
            }) (builtins.filter (p: builtins.elem p params) values.hosts.${n}.aspects)
          ) (builtins.attrNames abc)
        );
      hosts = builtins.mapAttrs (n: h: {
        aspects = map (p: if builtins.elem p params then "${p}-${n}" else p) h.aspects;
      }) abc;
    }
  ];
  cold = projectOf coldValues (relOf coldValues { }) (builtins.intersectAttrs dc coldValues.hosts);
  digest =
    p: n: builtins.hashString "sha256" (builtins.toJSON (marksOf p.nodes.${n}.classes.${dc.${n}}));
  parity = p: builtins.mapAttrs (n: _: digest p n) abc;

  # Each delivery class's terminal stamps its pin and peers.
  terminal =
    pin:
    { modules, extent, ... }:
    {
      inherit pin;
      marks = marksOf modules;
      peers = builtins.attrNames extent;
    };
  realizedOf =
    projected:
    genDelivery.realize { } {
      T1 = terminal "p1";
      T2 = terminal "p2";
    } projected;
in
{
  inherit
    rel
    shared
    dc
    sA
    eOf
    marksOf
    cold
    parity
    ;
  realized = realizedOf shared;
  remint = projectOf values remint abc;
  merged = projectOf values merged abc;
  rotated = projectOf values rotated abc;
  fanned = projectOf values rel { inherit (values.hosts) f; };
}
