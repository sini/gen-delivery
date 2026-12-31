# A COMPARISON THAT CANNOT BE MADE COSTS ITS OWN NAME AND NO OTHER.
#
# Host `h` holds two copies of `p` built apart, and each has a leaf that aborts when it is read. Whether they
# are one copy cannot be said. Every question by `itemAt` about anything else is answered, and so are the
# roots, what is undecided, `p`'s first copy and the other host. RED on a table that is one attribute set for
# the node: naming any key asks how many copies of `p` there are. What is refused is in `../tests-error.nix`.
#
# Beside each program stands its twin with a leaf that can be read. There `items` answers too, and `itemAt`
# says the same for every key, for the instances no item stands for, and for keys of no item.
{
  aspects,
  doorOver,
  genDelivery,
  genMerge,
  ...
}:
let
  inherit
    (import ../asked-alone-fixture.nix {
      inherit
        aspects
        doorOver
        genDelivery
        genMerge
        ;
    })
    agree
    answers
    program
    programs
    ;
  every = f: builtins.mapAttrs f (removeAttrs programs [ "lateMember" ]);
  # what `f`, `y`, `z`, what `z` includes, `x0` and the first `p` answer
  beside = {
    f = "f";
    p = "p";
    x0 = "x0";
    y = "y";
    z = "z";
    zz = "zz";
  };
in
{
  flake.tests.one-name-is-asked-alone.test-every-other-name-answers = {
    expr = every (name: _: (answers name (program name "unreadable")).other);
    # `top` cuts `x0` in one, for all that stands below it
    expected = every (name: _: beside // (if name == "cut" then { x0 = null; } else { }));
  };

  flake.tests.one-name-is-asked-alone.test-roots-undecided-and-the-other-host-answer = {
    expr = every (name: _: (answers name (program name "unreadable")).node);
    expected = every (
      name: _: {
        roots = 2;
        undecided =
          {
            undecided = [ [ "late" ] ];
            lateInSecond = [ [ "late" ] ];
            # two rows that name no aspect
            twoParts = [
              [ ]
              [ ]
            ];
          }
          .${name} or [ ];
        otherHost = "z zz";
      }
    );
  };

  # What the refused `p` stands beside in each program, by its own name.
  flake.tests.one-name-is-asked-alone.test-the-forms = {
    expr = every (name: _: (answers name (program name "unreadable")).own);
    expected = {
      applied = { };
      # copies written on two static aspects, which main compares for every question
      static = { };
      digest = { };
      # where no cut counts at any copy of `p`, the first says what it leads to
      cut.p = "p: y";
      cutAboveOne = { };
      # `s`, one copy for both users, leads to ann's part and to bob's
      parts.s = "s: w w";
      partsTwice = {
        s = "s: w w";
        w = "w w";
      };
      # each user's own first `p` is delivered whatever the others are, and so is its part
      partsOfP.w = "w w";
      # `q` in both copies and once more after them: `q`'s own comparison says it is one
      nested = {
        q = "q1: ";
        later = "q2: ";
      };
      nestedApart.q = "q1: ";
      nestedUnlike = { };
      listsUnlike = {
        only = "only";
        second = "p 1";
      };
      lateInSecond.n = [
        "n1 0"
        "n2 1"
      ];
      cutBeside = { };
      partsOrder.s = "s: ann bob";
      askOrder.only = "only";
      repeatHoldsOnly = { };
      nestedEqual = { };
      # the last `q` is refused by the name of what it waits for (`../tests-error.nix`)
      laterNumber = {
        first = "q0 0";
        beside = [
          "r1 0"
          "r2 1"
        ];
      };
      laterReversed = {
        q = [
          "q2 0"
          "q0 2"
        ];
        beside = [
          "r2 0"
          "r1 1"
        ];
      };
      laterTwoNames.q = "q2 2";
      laterBoundOnce = {
        q = "q2 2";
        p = "p 0";
      };
      # `q` in the second `p` alone: two `p` that include unlike lists are two
      inOne = {
        q = "q1: ";
        second = "p: q1 y";
      };
      # two aspects write one `s` with a guard in it: the instances of the second are no items
      heldByARepeat.held = "in in";
      undecided = { };
      twoParts = { };
    };
  };

  # A key of no item is null, whatever it looks like, and asks nothing. Not so beside two pending functions,
  # where a miss asks the whole fleet, as README says.
  flake.tests.one-name-is-asked-alone.test-no-item-stands-under-another-key = {
    expr = builtins.mapAttrs (name: _: (answers name (program name "unreadable")).none) (
      removeAttrs programs [
        "lateMember"
        "twoParts"
      ]
    );
    expected = builtins.mapAttrs (_: _: [ ]) (
      removeAttrs programs [
        "lateMember"
        "twoParts"
      ]
    );
  };

  # The same programs with a leaf that can be read: `itemAt` is `items`, key for key.
  flake.tests.one-name-is-asked-alone.test-it-says-what-the-enumeration-says = {
    expr = every (name: _: agree (program name "readable"));
    expected = every (_: _: [ ]);
  };

  # An undecided member refuses the roots, and no other question.
  flake.tests.one-name-is-asked-alone.test-an-undecided-member-stops-its-own-reach = {
    expr = (answers "lateMember" (program "lateMember" "unreadable")).other;
    expected = beside;
  };

  # The number that is refused while the two `p` cannot be compared, once they can: they are one, so what is
  # written in the second does not count.
  flake.tests.one-name-is-asked-alone.test-the-number-that-waited = {
    expr = {
      later = (answers "laterNumber" (program "laterNumber" "readable")).nth 3;
      equal = (answers "nestedEqual" (program "nestedEqual" "readable")).nth 2;
      unlike = (answers "nestedUnlike" (program "nestedUnlike" "readable")).nth 2;
    };
    expected = {
      later = "q2 1";
      equal = "q2 1";
      unlike = "q3 2";
    };
  };

  # Two equal copies are one, and it leads on from either place: the first stands below what cuts `x0`, the
  # second does not. While they cannot be compared this is refused (`../tests-error.nix`).
  flake.tests.one-name-is-asked-alone.test-a-copy-leads-on-from-either-place = {
    expr = (answers "cutAboveOne" (program "cutAboveOne" "readable")).first;
    expected = "p: x0";
  };
}
