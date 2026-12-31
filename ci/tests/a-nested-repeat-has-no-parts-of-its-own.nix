# A NAMED VALUE INSIDE A COPY THAT REPEATS ONE OUTSIDE IT IS DELIVERED AS THAT ONE, WITH ITS PARTS.
#
# A function per user lists `n { s { w } }` and `m { n { s { w } } }`, and a static aspect lists another `s`.
# The kept `m` holds an `n` that is delivered as the first one, so the parts below it are not `m`'s to look
# for. RED where they are: the `s` inside is taken for the first `s` of the host, which is static and leads to
# no `w`, and the host is refused as undecided.
{
  aspects,
  doorOver,
  genDelivery,
  genMerge,
  ...
}:
let
  F = import ../cuts-fixture.nix {
    inherit
      aspects
      doorOver
      genDelivery
      genMerge
      ;
  };
  inherit (F) inc m;
  inherit (aspects) guard pred;
  named =
    name: mark: includes:
    { inherit name; } // m mark // inc includes;
  s = named "s" "s" [ "w" ];
  n = named "n" "n" [ s ];
  # what host `h` has by `membershipGraph`, `project` and `realize`, in both list orders
  program =
    static: written:
    F.both (o: {
      scopes.h = o [
        "a"
        "f"
      ];
      fns.f = { host, ... }: inc [ ({ user, ... }: inc (o written)) ];
      defs = [
        {
          a = inc static;
          w = guard (pred.has "user") (m "w");
        }
      ];
    });
  other = [ (named "s" "other" [ ]) ];
in
{
  flake.tests.a-nested-repeat-has-no-parts-of-its-own.test-its-parts-are-the-first-ones = {
    expr = {
      nested = program other [
        n
        (named "m" "m" [ n ])
      ];
      # CONTROLS: without the static `s`, without the `n` outside, and one level less deep
      noStatic =
        program
          [ ]
          [
            n
            (named "m" "m" [ n ])
          ];
      noRepeat = program other [ (named "m" "m" [ n ]) ];
      oneLevel = program other [
        s
        (named "m" "m" [ s ])
      ];
    };
    expected = {
      nested = "m n other s w w";
      noStatic = "m n s w w";
      noRepeat = "m n other s w w";
      oneLevel = "m other s w w";
    };
  };
}
