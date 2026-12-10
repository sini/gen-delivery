# Subtree routes (den-hoag-esbvg, arm C2): a gather crosses entity boundaries by what the route IS, never
# by a class or node name. The fixture is `../subtree-fixture.nix`; G5, G5′ and G6 (refusals) are in
# `tests-error-forward.nix`. `delivered` is the target's realized `bale` items (each gathered node's own
# name), read through `realize`. The RED named per cell was driven on this tree under a plant
# (reports/den-hoag-esbvg-c2-build-v0.md).
{
  genDelivery,
  aspects,
  genMerge,
  lib,
  ...
}:
let
  fx = import ../subtree-fixture.nix {
    inherit
      genDelivery
      aspects
      genMerge
      lib
      ;
  };
  g1 = fx.run "loom" "loom";
  # The open gather at loom (declared order [0]) beside a one-node route from nTuft (marked, never
  # gathered) at `order`, realized at loom. The list merge realizes the bucket last-first, so the route
  # declared after the whole gather reads first, and the gather follows in its order reversed.
  afterGather = [
    "nTuft"
    "nFibre"
    "nThread"
    "nBolt"
    "bobbin"
    "loom"
  ];
  beside =
    order:
    fx.realizeRoutes "loom" [
      (fx.gather (fx.subtreeFrom "loom"))
      (fx.one order "nTuft")
    ];
in
{
  flake.tests.subtree-routes = {
    # The relation publishes the innermost view by identity (gen-aspects), and `project` carries it with
    # the one-step containment to `forward`.
    test-subtree-innermost-as-published = {
      expr = {
        inherit (fx.projected) innermost;
        carried = fx.projected.containment == fx.relation.containment;
      };
      expected = {
        innermost = {
          bobbin = [ "bobbin" ];
          loom = [ ];
          nBolt = [ "bolt" ];
          nFibre = [ "fibre" ];
          nMix = [
            "selvage"
            "thread"
          ];
          nThread = [ "thread" ];
          nTuft = [ "tuft" ];
        };
        carried = true;
      };
    };
    # G1, the open gather: neither the root nor the target binds an entity, so the route walks `across`
    # from the top and gathers every node whose innermost entities are all reached. RED (gen-delivery
    # main): the subtree form is refused by name.
    test-subtree-g1-open-gather = {
      expr = g1;
      expected = {
        openRoutes = [ "loom/gather" ];
        check = true;
        delivered = [
          "nFibre"
          "nThread"
          "nBolt"
          "bobbin"
          "loom"
        ];
        withheld = [ "loom/gather|selvage:across:marked" ];
      };
    };
    # G2, the #694 control: a root inside an entity walks `within`, which every containment member
    # withholds. RED (every route `across`): nBolt nThread nFibre.
    test-subtree-g2-enclosed-root-stops-at-the-next-entity = {
      expr = fx.run "nBolt" "nBolt";
      expected = {
        openRoutes = [ ];
        check = true;
        delivered = [ "nBolt" ];
        withheld = [ "loom/gather|thread:within:containment" ];
      };
    };
    # G2b, the receiver conjunct: an open root into a target inside an entity walks `within`. RED (the
    # root conjunct alone): loom bobbin nBolt nThread nFibre.
    test-subtree-g2b-enclosed-target-walks-within = {
      expr = fx.run "loom" "nBolt";
      expected = {
        openRoutes = [ ];
        check = true;
        delivered = [ "loom" ];
        withheld = [
          "loom/gather|bobbin:within:containment"
          "loom/gather|bolt:within:containment"
          "loom/gather|selvage:within:containment+marked"
        ];
      };
    };
    # G3, isolation: the open gather never enters the marked selvage, so nTuft and nMix are absent and the
    # diagnostic names the `marked` mark. RED (`marked` read as a boundary only): nMix and nTuft
    # delivered, nothing withheld.
    test-subtree-g3-isolation-is-entered-by-no-walk = {
      expr = {
        nTuft = builtins.elem "nTuft" g1.delivered;
        nMix = builtins.elem "nMix" g1.delivered;
        inherit (g1) withheld;
      };
      expected = {
        nTuft = false;
        nMix = false;
        withheld = [ "loom/gather|selvage:across:marked" ];
      };
    };
    # G4, the root conjunct: a root inside an entity into an open target walks `within`. RED (the target
    # conjunct alone): nBolt nThread nFibre.
    test-subtree-g4-enclosed-root-into-an-open-target = {
      expr = fx.run "nBolt" "loom";
      expected = {
        openRoutes = [ ];
        check = true;
        delivered = [ "nBolt" ];
        withheld = [ "loom/gather|thread:within:containment" ];
      };
    };
    # G7, membership by IDENTITY on disjoint names: node `bobbin` is spelled as an identifier, and
    # nThread's entities are bolt and thread by identity, so loom → nThread walks `within`. RED
    # (membership by node name): `across`, delivering bobbin's content into a receiver inside thread.
    test-subtree-g7-membership-by-identity = {
      expr = fx.run "loom" "nThread";
      expected = {
        openRoutes = [ ];
        check = true;
        delivered = [ "loom" ];
        withheld = [
          "loom/gather|bobbin:within:containment"
          "loom/gather|bolt:within:containment"
          "loom/gather|selvage:within:containment+marked"
        ];
      };
    };
    # The expansion's gather position is a sub-key read after `order`, never part of it: the whole gather
    # stands at its declared [0]. The control: a route at [1] lands after the whole gather.
    test-subtree-a-gather-before-a-later-declared-route = {
      expr = beside [ 1 ];
      expected = afterGather;
    };
    # [0] and [0,1] are distinct declared orders: no tie. RED (the position folded into `order` as
    # `order ++ [ j ]`): the gather's second cell ties [0,1] and refuses under an order nobody declared.
    test-subtree-a-gather-ties-no-route-it-does-not-share-an-order-with = {
      expr = beside [
        0
        1
      ];
      expected = afterGather;
    };
    # [0] < [0,0,5], so the whole gather precedes the route. RED (`order ++ [ j ]`): the route is spliced
    # into the gather, after its first cell.
    test-subtree-a-gather-is-never-spliced-by-a-later-declared-route = {
      expr = beside [
        0
        0
        5
      ];
      expected = afterGather;
    };
    # G8, intersection: nMix's innermost thread is reached and selvage is withheld, so nMix is not
    # gathered (ADR-0026: a union would carry it across the mark that withheld selvage). RED (union over
    # innermost): nMix delivered.
    test-subtree-g8-every-innermost-entity-must-be-reached = {
      expr = {
        nMix = builtins.elem "nMix" g1.delivered;
        innermost = fx.projected.innermost.nMix;
      };
      expected = {
        nMix = false;
        innermost = [
          "selvage"
          "thread"
        ];
      };
    };
  };
}
