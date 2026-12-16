# THE STANDALONE ENTRY'S OWN DEFAULTS — the cells no other cell in this repository can be.
#
# Every other cell here takes `genDelivery` from `ci/flake.nix`, which builds it with `import ../lib`
# from ci's own flake INPUTS, so the root shim is never evaluated and its `ci/flake.lock`-backed
# defaults are never forced. That is precisely where this library's non-flake contract lives:
# `import ./. { }` must produce the same library the flake path does, resolving every dependency
# from `./ci/flake.lock` with no argument supplied and no search path consulted.
#
# ★★ THE CALL IS ARITY-DISPATCHED, NOT `import ../.. { }`. A dependency-free library publishes its
# root as a bare VALUE rather than a function, so the literal application is wrong at those roots by
# design; `if builtins.isFunction v then v { } else v` is the one form total over the roster, and it
# is the same construct the shim's own `dep` uses. Writing the literal here would make these cells
# assert a call convention the ecosystem deliberately does not have.
#
# ★★★ THREE CELLS, ONE ORACLE, AND THE FIRST TWO ARE HERMETIC. The obligation is per DEPENDENCY
# PATH, not per library: a cell that reds when ANY ONE dependency is unreachable measures a
# disjunction while reading like a conjunction, and a previous cell here certified this library at 1
# of its 2 paths while green — and its comment claimed both. The three below split the claim so
# nothing carries a coverage figure only a comment states:
#   1. `…-defaults-to-its-own-node` — every WIRED dependency resolves to a node of ITS OWN
#      repository. `expr` and `expected` are both `mapAttrs` over the shim's own formal-to-path map,
#      so the domain is whatever the root wires and never a hand-written list.
#   2. `…-is-the-libs-own-formals` — the DENOMINATOR, taken independently of that map, so an empty
#      map cannot read as a pass.
#   3. `…-forces-every-dependency` — the FORCING half, and the only non-hermetic cell in this file.
#
# ★★ AND FOUR CELLS BELOW THEM, CLOSING THREE INVARIANTS THE THREE ABOVE REST ON, EACH OF WHICH READ
# FULLY GREEN ON A TREE CARRYING ITS OWN DEFECT AT ALL FOUR TRANCHE-1 LIBRARIES before they existed:
# the shim's `wire` default (with its control), the `follows` walk — declared ONCE, in `default.nix`,
# and READ here rather than transcribed, so the control over a hermetic fixture lock is the whole
# oracle for that rule — and channel 2 of the shim's three, the `inputs` override bag.
#
# ★★ THE DOMAIN IS THE WIRED SET, NOT THE DECLARED SET — AND IT IS THE `deps` HALF OF THE RECORD
# THE SHIM'S BODY HANDS TO `wire`, NOT THE ATTRSET `./lib` RECEIVES. The two coincide only while
# `wire`'s own default is `{ deps, fetch, lock }: import ./lib deps`, which is a property of ONE LINE OF
# TEXT and is held by `…-the-wire-default-is-the-librarys-own-application` below and by nothing else.
# `paths` reads the `deps` handed to `wire`, so a formal that is declared and never threaded into it
# is invisible to every cell over it. That is a domain statement rather than a gap — the shim's
# declared formals are read by the DENOMINATOR cell against `../../lib`'s own, which is where a stray
# formal surfaces.
#
# ★★★ THE THIRD CELL IS NOT HERMETIC, AND THAT IS ITS WHOLE POINT. Forcing the defaults IS
# `builtins.fetchTarball`, so it reaches the network — the accepted price of measuring the thing at all,
# and the reason it sits apart from the suites that must not. It remains PURE: `fetchTarball` on a
# locked node is narHash-addressed, with no channel and no `<…>`.
#
# ★★ AND IT NEEDS NO WORKLOAD, WHICH IS THE WHOLE OF WHAT THE SHIM'S EAGER BODY BUYS. Of the three
# members this library publishes two are lambdas and the third is a layer-order list independent of
# the substrate, and neither `builtins.deepSeq` nor a per-member force enters a lambda — so a force
# of the SURFACE reaches nothing, and the cell that stood here had to project and realize a
# hand-built registry to reach the resolver at all. The shim now forces its dependencies at the
# boundary, so a WHNF force of the root reaches every one of them whatever the surface's shape.
# Driven per path, seal one and resolve the rest: landed body 0 of 2, landed cell 1 of 2, eager body
# 2 of 2.
{
  genDelivery,
  lockedRepo,
  prelude,
  ...
}:
let
  entry = import ../..;
  dispatched = if builtins.isFunction entry then entry { } else entry;

  # ★★ THE SEAM-CLOSING ARGUMENT SET, BOUND RATHER THAN WRITTEN AT THE APPLICATION. `dep` stops the
  # resolver at the path instead of fetching it, and replacing `wire` publishes the whole record the
  # body hands TO `wire` — whose `deps` half is the attrset `./lib` receives only while `wire`'s own
  # default is `{ deps, fetch, lock }: import ./lib deps`, a text property the cell at the foot of this
  # file is what holds, and whose `fetch` half carries the shim's own `follows` rule, which is why
  # nothing below transcribes that rule. So this application is hermetic by CONSTRUCTION and not by
  # luck. It is bound because an argument set written as a literal at `import ../..` is the
  # bare-application shape this domain's structural cells refuse.
  # ★★ THE ROOT CHECKS ITS ARGUMENTS WITH ITS OWN `prelude` (`prelude.checkOptions`, unconditionally),
  # so the seam cannot leave prelude's path as a bare list: `dep` answers a real prelude for
  # prelude's own path, carrying that path as `__segs`, and every other path stays the path itself.
  preludeSegs = [ "gen-prelude" ];
  pathArgs = {
    dep = segs: if segs == preludeSegs then prelude // { __segs = segs; } else segs;
    wire = args: args;
  };
  seam = import ../.. pathArgs;
  paths = seam.deps;

  # ★★★ THE SHIM'S OWN RESOLVER, READ RATHER THAN RETRANSCRIBED. `default.nix` holds the ONE
  # declaration of the `follows` rule in this library and publishes it in the record its body hands
  # to `wire`; this is that binding and not a copy of it. So the fixture control below drives the
  # expression the shim itself resolves with, and `…-defaults-to-its-own-node` resolves the shim's
  # declared paths by the shim's own rule rather than by a second copy that can agree with its own
  # expectation while both are wrong.
  shimResolve = seam.fetch.resolve;

  # ★ THE ROOT LOCK, READ AS PURE DATA — and the rule that walks it is NO LONGER TRANSCRIBED HERE:
  # `shimResolve` above IS `default.nix`'s binding. A direct edge IS the node key; a `follows` value
  # is a PATH resolved segment by segment from this lock's own root. Never `lock.nodes.<label>` — a
  # last-segment shortcut reads a DIFFERENT node, and a ci lock routinely carries several same-named
  # ones. Reading the lock is pure data; nothing here fetches.
  lock = seam.lock;

  # ★★ THE RESOLVER IS BOUND OVER ITS LOCK, AND THAT IS WHAT MAKES ITS CONTROL EXPRESSIBLE AT ALL. A
  # `repoOf` closed over THIS lock has no free parameter, so a control could only re-assert the main
  # arm's own value; taking the lock as an argument is what puts the control AT AN INPUT THE MAIN ARM
  # DOES NOT USE. `shimResolve` takes its lock the same way and for the same reason — which is why
  # `default.nix` publishes the LOCK-PARAMETERISED rule rather than its own applied `fetch`. The
  # `lock` formal here deliberately shadows the binding above.
  #
  # ★★★ AND THE CONTROL IS NOT CEREMONY, IT IS THE ENTIRE ORACLE FOR THIS RULE — which this library
  # declares EXACTLY ONCE, in `default.nix`, so *this rule* now names one expression and not two.
  # MEASURED at the four tranche-1 libraries while the cell still carried a second copy of the fold:
  # with the SHIM's fold replaced by the `lock.nodes.<last segment>` shortcut its own comment
  # forbids, the entry suite read FULLY GREEN at all four. 3 of their 13 wired paths resolve to a
  # DIFFERENT NODE under that shortcut and two of those at a different REVISION — but `locked.repo`
  # is identical under both rules at all 13, so `…-defaults-to-its-own-node` cannot discriminate a
  # resolver on this library's real lock at all. A hermetic fixture is the only thing that can, and
  # it now drives the SHIM's binding: with that same shortcut written into `default.nix`'s `resolve`,
  # the control below reds — rc 1, and exactly one failing cell, at all four tranche-1 libraries.
  #
  # ★ THE REPOSITORY OF A NODE IS READ BY gen-harness `lockedRepo` (`lock-node.nix`), the one home of
  # the rule `ci-self-input.nix`'s scanner states. A node naming no repository reads `null`, which the
  # cell reports as a mismatch rather than throwing.
  repoOf = lock: segs: lockedRepo lock.nodes.${shimResolve lock segs}.locked;

  # ★ THE FIXTURE LOCK, AND IT IS TWO CLAIMS IN ONE SHAPE. `root → a` is a DIRECT edge, where the
  # value IS the node key; `a-node → b` is a `follows` PATH resolved from the lock's own root — so
  # both branches of `following` are exercised. Walking `[ "a" "b" ]` lands on `the-walked-node`;
  # indexing the last segment lands on the unrelated node keyed `b`. The two rules disagree BY
  # CONSTRUCTION, which is what makes the control total over every library rather than over the ones
  # whose own lock happens to disagree. It is a literal: nothing here reads a file or fetches.
  followsFixture = {
    root = "root";
    nodes = {
      root.inputs = {
        a = "a-node";
        elsewhere = "the-walked-node";
      };
      a-node.inputs.b = [ "elsewhere" ];
      the-walked-node.locked.repo = "gen-walked";
      b.locked.repo = "gen-indexed";
    };
  };

  # ★★ THE SHIM'S `wire` DEFAULT, COUNTED AS TEXT. `[[:space:]]` spans the newline a formatter may
  # put anywhere inside the default, and COMMENTS ARE STRIPPED FIRST — load-bearing here rather than
  # prophylactic, because the shim's own prose quotes this default, so an unstripped scan keeps
  # reading 1 on a file whose CODE has been rewired. Bound once and read by BOTH cells below: two
  # literals spelled the same are two predicates, and the control would then guard only its own copy.
  wireNeedle = ''wire[[:space:]]*\?[[:space:]]*[{][[:space:]]*deps[[:space:]]*,[[:space:]]*fetch[[:space:]]*,[[:space:]]*lock[[:space:]]*,?[[:space:]]*[}][[:space:]]*:[[:space:]]*import[[:space:]]+\./lib[[:space:]]+deps[[:space:]]*,'';
  countWire =
    text:
    builtins.length (
      builtins.filter builtins.isList (
        builtins.split wireNeedle (
          builtins.concatStringsSep "" (builtins.filter builtins.isString (builtins.split "#[^\n]*" text))
        )
      )
    );

  # ★ THE THIRD NEEDLE, AND IT SCANS THE COMPLEMENT OF THE ONE PERMITTED SHAPE, never the defect's
  # spelling: every binding of `lock` is captured, and any right-hand side other than `seam.lock` is
  # offending — so a path bound a statement earlier, an aliased `readFile` and a read moved into a
  # second file red exactly as the 2026-09-16 reversion does. The leading class keeps `lockPath =`
  # and `seedlock =` out, `[^=;]` keeps `lock ==` out, and `seamBound` counts the permitted shape
  # itself, so a binding moved into an `inherit`, which no `lock =` scan can see, reds on its
  # absence. COMMENTS ARE STRIPPED FIRST, for the reason `wireNeedle`'s scan strips them.
  lockBindingNeedle = "(^|[^[:alnum:]_'-])lock[[:space:]]*=([^=;][^;]*);";
  lockBindingsOf =
    text:
    let
      rhss = map (m: builtins.elemAt m 1) (
        builtins.filter builtins.isList (
          builtins.split lockBindingNeedle (
            builtins.concatStringsSep "" (builtins.filter builtins.isString (builtins.split "#[^\n]*" text))
          )
        )
      );
      isSeam = rhs: builtins.match "[[:space:]]*seam[.]lock[[:space:]]*" rhs != null;
    in
    {
      offending = builtins.length (builtins.filter (rhs: !isSeam rhs) rhss);
      seamBound = builtins.length (builtins.filter isSeam rhss);
    };
  # ★★★ THE FIXED-OUTPUT FETCH RULE, COUNTED AS TEXT. `default.nix`'s `fetch` binding is the one place
  # this library fetches, and Nix publishes no default, so the reading that `src` takes that rule is
  # textual, as `countWire`'s is. COMMENTS ARE STRIPPED, then EVERY whitespace character is deleted, so
  # a formatter's line breaking cannot move the reading. Bound once and read by both cells below.
  fetchRule = ''
    fetch = {
      inherit resolve;
      node = resolve lock;
      locked =
        locked:
        if builtins.attrNames locked == [ "lastModified" "narHash" "owner" "repo" "rev" "type" ] && locked.type == "github" then
          let tarball = builtins.fetchTarball { url = "https://github.com/''${locked.owner}/''${locked.repo}/archive/''${locked.rev}.tar.gz"; sha256 = locked.narHash; }; in
          builtins.seq (builtins.path { name = "source"; sha256 = locked.narHash; path = tarball; }) tarball
        else
          throw "gen-delivery: a locked node of type `''${toString (locked.type or null)}` with attributes ''${toString (builtins.attrNames locked)} has no fixed-output form here; refusing rather than falling back to fetchTree";
    };
  '';
  # The comment marker, spelled as a JSON escape so that no `#` stands inside a string literal on any
  # line here: a line-wise comment strip cuts at the first `#` and would truncate live code there.
  commentMarker = builtins.fromJSON ''"\u0023"'';
  fetchSrcLine = "src ? segs: fetch.locked lock.nodes.\${fetch.node segs}.locked,";
  countFetch =
    text:
    let
      dense =
        s:
        builtins.replaceStrings [ " " "\n" "\t" ] [ "" "" "" ] (
          builtins.concatStringsSep "\n" (
            map (l: builtins.head (builtins.split commentMarker l)) (
              builtins.filter builtins.isString (builtins.split "\n" s)
            )
          )
        );
      occurrences =
        needle: hay:
        (builtins.stringLength hay - builtins.stringLength (builtins.replaceStrings [ needle ] [ "" ] hay))
        / builtins.stringLength needle;
      d = dense text;
    in
    {
      fetchTree = occurrences "builtins.fetchTree" d;
      rule = occurrences (dense fetchRule) d;
      src = occurrences (dense fetchSrcLine) d;
    };

  # ★ ONE REAL SIX-KEY `github` NODE, so that in C3's `extraKey` arm the added `host` key is the ONLY
  # difference from an admitted node: a fixture missing `lastModified` lets a rule that ignores `host`
  # pass. The arm is not named for the key, which is no word of this library's vocabulary (ADR-0035).
  githubNode = {
    lastModified = 0;
    narHash = "sha256-AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=";
    owner = "sini";
    repo = "gen-prelude";
    rev = "0000000000000000000000000000000000000000";
    type = "github";
  };
  refusesFetch =
    locked: !(builtins.tryEval (builtins.deepSeq (seam.fetch.locked locked) true)).success;
  # An unknown root argument, with nothing the root may fetch. The argument set is bound, not
  # written at the application, so `…-never-applied-to-a-literal` holds for this file too.
  plantedArgs = {
    inherit prelude;
    src = _: throw "entry rootPlanted: a dependency was resolved before the check";
    bogus = 1;
  };
  rootPlanted = import ../.. plantedArgs;
in
{
  # The seam still reads prelude's path from the formal-to-path map, through the injected `__segs`.
  flake.tests.entry.test-the-seam-still-reads-preludes-path = {
    expr = seam.deps.prelude.__segs;
    expected = preludeSegs;
  };

  # An unknown argument at the root is refused catchably.
  flake.tests.entry.test-an-unknown-root-argument-is-caught = {
    expr = !(builtins.tryEval (builtins.deepSeq rootPlanted true)).success;
    expected = true;
  };

  # The two entry paths are ONE library. `genDelivery` is built from ci's flake inputs, `dispatched`
  # from the same `ci/flake.lock` read as data — so this compares the two suppliers of one
  # construction rather than an expression with itself.
  flake.tests.entry.test-the-defaulted-entry-publishes-the-flake-surface = {
    expr = builtins.attrNames dispatched;
    expected = builtins.attrNames genDelivery;
  };

  # ★★ EVERY WIRED DEPENDENCY RESOLVES, AND RESOLVES TO A NODE OF ITS OWN REPOSITORY. The shim states
  # its intent as a PATH; this resolves that path through the same lock by the same rule and asks
  # which repository the node it lands on belongs to. A path repointed at a live-but-wrong dependency
  # — the failure a surface comparison and a whole-seam seal both pass — reds here, naming the formal
  # and the repository it reached.
  #
  # ★ STATED CEILING: `locked.repo` is neither `owner` nor node identity. A same-named repository
  # under another owner passes, and so does a path repointed at a DIFFERENT NODE of the right
  # repository — the shim's declared path is the only statement of intent, so there is no independent
  # `expected` to compare a resolved node against. Recorded open rather than repaired.
  flake.tests.entry.test-every-wired-dependency-defaults-to-its-own-node = {
    expr = builtins.mapAttrs (_: p: repoOf lock (p.__segs or p)) paths;
    expected = builtins.mapAttrs (formal: _: "gen-" + formal) paths;
  };

  # ★★★ THE DISCRIMINATING HALF OF THE CELL ABOVE — and for the `follows` rule it is the whole
  # oracle, not a supplement to one, because the rule has ONE declaration and `repoOf` is built over
  # it. The two arms SHARE `repoOf`, hence share `shimResolve`, hence share `default.nix`'s own
  # fold; this one exercises it AT AN INPUT THE MAIN ARM DOES NOT USE, a hand-written lock whose
  # path walk and whose last-segment shortcut land on different nodes by construction. Replace the
  # fold in `default.nix` with the shortcut and this reds at every library carrying this file —
  # measured rc 1 with exactly one failing cell at all four tranche-1 libraries, where the same plant
  # read fully green while
  # this file still transcribed the rule a second time. The cell above cannot be relied on to: it
  # reads `locked.repo`, and at tranche 1 the two rules agreed on `locked.repo` at all 13 wired
  # paths while disagreeing on the NODE at 3 of them — so it red at none of the four.
  flake.tests.entry.test-control-the-follows-resolver-discriminates = {
    expr = repoOf followsFixture [
      "a"
      "b"
    ];
    expected = "gen-walked";
  };

  # ★★ THE DENOMINATOR, TAKEN INDEPENDENTLY — without it the cell above is vacuous over an empty map.
  # `paths` is what the root WIRES; `functionArgs (import ../../lib)` is what the library REQUIRES,
  # read from a different file by a different builtin. A dependency dropped from the shim's body reds
  # here even though every surviving path still resolves.
  flake.tests.entry.test-the-wired-dependency-set-is-the-libs-own-formals = {
    expr = builtins.attrNames paths;
    expected = builtins.attrNames (builtins.functionArgs (import ../../lib));
  };

  # ★★★ THE DEFAULTS THEMSELVES, FORCED. `builtins.seq` of the dispatched root runs the shim's eager
  # body, which forces every wired dependency to WHNF before `./lib` sees it — so this reaches a
  # nonexistent node, an unresolvable follows path or a throwing root at the BOUNDARY, on every path,
  # rather than wherever a consumer first happens to reach one.
  #
  # ★ THE FORCE STOPS AT WHNF, DELIBERATELY: `seq` of an attrset does not force its members, so this
  # never reaches into a dependency's own surface and a member a dependency deliberately refuses to
  # build is not an exception to it.
  flake.tests.entry.test-the-defaulted-entry-forces-every-dependency = {
    expr = builtins.seq dispatched "forced";
    expected = "forced";
  };

  # ★★★ THE SHIM'S OWN `wire` DEFAULT, AND IT IS WHAT EVERY HERMETIC CELL ABOVE RESTS ON. `paths` is
  # the `deps` half of the record the shim's body hands to `wire` — it is the attrset `./lib`
  # RECEIVES only while `wire`'s own default is `{ deps, fetch, lock }: import ./lib deps`, and no cell
  # above reads that default: the two hermetic cells REPLACE `wire` with `args: args`, the forcing
  # cell stops at WHNF of whatever `wire` returned, and the surface cell compares `attrNames`, which
  # `./lib`'s structure fixes independently of its arguments. MEASURED, both arms in one run: with
  # the default replaced by `args: import ./lib (args // { <a wired formal> = throw "…"; })` this
  # suite read FULLY GREEN at all four tranche-1 libraries, while `deepSeq (import ./. { }) "ok"`
  # read rc 1 at two of them against a clean rc 0 — a demonstrably broken library under a green
  # suite.
  #
  # ★★ THE READING IS IRREDUCIBLY TEXTUAL, AND THAT IS THE SEAM'S OWN REASON FOR EXISTING: Nix
  # publishes WHETHER a formal has a default and never WHAT it is, so there is no semantic
  # construction to compare against. It is the same argument
  # `test-the-entry-is-never-applied-to-a-literal` carries in this domain — the edit that
  # reintroduces the defect is the same edit that would remove any semantic instrument for it.
  flake.tests.entry.test-the-wire-default-is-the-librarys-own-application = {
    expr = countWire (builtins.readFile ../../default.nix);
    expected = 1;
  };

  # ★★★ THE DISCRIMINATING HALF, IN THREE ARMS BECAUSE THE PREDICATE HAS THREE WAYS TO BE DEAD. Both
  # cells read the one `countWire` binding, and this one exercises it AT AN INPUT THE MAIN ARM DOES
  # NOT USE — assembled fixtures, never `../../default.nix`. `exact` proves it can count the real
  # default at all; `rewired` proves it refuses the one-token corruption the main arm exists to
  # catch; `commented` proves the comment strip is LIVE, and that arm is the sharp one — the same
  # text unstripped reads 1, which is precisely the false green a scan of a self-documenting shim
  # would otherwise return.
  flake.tests.entry.test-control-the-wire-default-check-discriminates = {
    expr = {
      exact = countWire "wire ? { deps, fetch, lock }: import ./lib deps,";
      rewired = countWire ''wire ? { deps, fetch, lock }: import ./lib (deps // { x = throw "no"; }),'';
      commented = countWire ''
        # wire ? { deps, fetch, lock }: import ./lib deps,
        wire ? { deps, fetch, lock }: import ./lib (deps // { }),
      '';
    };
    expected = {
      exact = 1;
      rewired = 0;
      commented = 0;
    };
  };

  # ★★★ CHANNEL 2 — THE `inputs` OVERRIDE BAG. The shim declares three channels and one precedence:
  # a named formal wins, the bag is next, tested by attrset membership, and the ci lock is the
  # default. Every cell above exercises the LOCK, so a formal transcribed as `x ? dep [ … ]` instead
  # of `x ? inputs.gen-x or (dep [ … ])` leaves its override silently ignored — MEASURED, both arms
  # in one run: on that one edit the supplied override is dropped and the whole entry suite reads
  # green. ★ It matters most where the flake arm is UNAPPLIED — the root published as `import ./.`
  # rather than applied — because there the bag is the ONLY override path a consumer has. At tranche
  # 1 that was three of the four.
  #
  # ★★ TOTAL OVER THE WIRED SET BY CONSTRUCTION. `expr` and `expected` are both derived from
  # `paths`, so the domain is whatever the root wires and never a hand-written list, and the
  # denominator is taken independently by `…-is-the-libs-own-formals`, so an empty map cannot read as
  # a pass. The sentinels are DISTINCT per formal, so a bag key wired to the wrong formal reds too.
  # It is hermetic: `pathArgs` closes `dep`, and with every formal overridden no default is reached.
  flake.tests.entry.test-the-inputs-bag-overrides-every-wired-default =
    let
      overrides = builtins.mapAttrs (formal: _: "the ${formal} override, from the inputs bag") paths;
      bag = builtins.listToAttrs (
        map (formal: {
          name = "gen-" + formal;
          value =
            if formal == "prelude" then prelude // { __marker = overrides.prelude; } else overrides.${formal};
        }) (builtins.attrNames paths)
      );
    in
    {
      expr =
        builtins.mapAttrs (_: v: v.__marker or v)
          (import ../.. (pathArgs // { inputs = bag; })).deps;
      expected = overrides;
    };

  # ★★★ `…-defaults-to-its-own-node` COMPARES A REPOSITORY NAME, SO IT CANNOT TELL WHICH LOCK IT
  # READ: two locks naming one repository at two revisions agree on `locked.repo`. Measured
  # 2026-09-16 (`specs/2026-09-15-gen-pin-source-split-spec.md` §2.2): `lock` above left reading the
  # ci lock after `default.nix` had moved to the root lock, and that cell stayed green. There is no
  # independently declared revision to compare against, so the fix is not a comparison: `lock` is
  # read through `seam`, the value `default.nix`'s own `fetch` closes over — the move this file
  # already makes for `resolve`. This cell makes the sharing an obligation: THIS FILE'S OWN TEXT
  # binds `lock` exactly once, to `seam.lock`, and to nothing else anywhere.
  flake.tests.entry.test-the-lock-is-read-through-the-shims-own-seam = {
    expr = lockBindingsOf (builtins.readFile ./entry.nix);
    expected = {
      offending = 0;
      seamBound = 1;
    };
  };

  # ★★ THE DETECTOR IS SHOWN ABLE TO FIRE on each way a second read of the lock comes back, and
  # silent on the permitted shape. ASSEMBLED, NOT WRITTEN: every fixture binding is split inside
  # `lock`, so the main arm's scan of this file does not read the fixtures as bindings of its own.
  flake.tests.entry.test-control-the-lock-provenance-check-discriminates = {
    expr = builtins.mapAttrs (_: lockBindingsOf) {
      permitted = "  lo" + "ck = seam.lock;\n";
      ciLock = "  lo" + "ck = builtins.fromJSON (builtins.readFile ../flake.lock);\n";
      reflowed =
        "  lo" + "ck =\n    builtins.fromJSON\n      (builtins.readFile\n        ../../flake.lock);\n";
      pathBound =
        "  lockPath = ../../flake.lock;\n  lo" + "ck = builtins.fromJSON (builtins.readFile lockPath);\n";
      aliased =
        "  readLock = builtins.readFile;\n  lo" + "ck = builtins.fromJSON (readLock ../../flake.lock);\n";
      secondFile = "  lo" + "ck = import ./lock-reader.nix;\n";
      inherited = "  inherit (import ./lock-reader.nix) lock;\n";
    };
    expected = {
      permitted = {
        offending = 0;
        seamBound = 1;
      };
      ciLock = {
        offending = 1;
        seamBound = 0;
      };
      reflowed = {
        offending = 1;
        seamBound = 0;
      };
      pathBound = {
        offending = 1;
        seamBound = 0;
      };
      aliased = {
        offending = 1;
        seamBound = 0;
      };
      secondFile = {
        offending = 1;
        seamBound = 0;
      };
      inherited = {
        offending = 0;
        seamBound = 0;
      };
    };
  };

  # ★★★ C1: `src` TAKES THE FIXED-OUTPUT RULE, AND `builtins.fetchTree` IS GONE FROM `default.nix`.
  # Upstream Nix's `fetchTree` of a locked `github` node looks its revision up in the git tarball
  # cache per process even when the store path is valid; `fetchTarball` keyed on the node's `narHash`
  # does not, once a read-write evaluation has made that path valid (the rule's `builtins.path`,
  # den #808). This cell is also the one that sees a URL-template typo: C4 cannot on a warm store,
  # because the URL is read only on a miss.
  flake.tests.entry.test-the-fetch-rule-is-the-fixed-output-rule = {
    expr = countFetch (builtins.readFile ../../default.nix);
    expected = {
      fetchTree = 0;
      rule = 1;
      src = 1;
    };
  };

  # ★★ C2: `countFetch` SHOWN ABLE TO FIRE, at inputs the main arm does not use. `planted` is the
  # shipped `fetchTree` line, `commented` proves the comment strip is live, and `urltypo` is the
  # template typo C1 exists to catch.
  flake.tests.entry.test-control-the-fetch-rule-check-discriminates = {
    expr = {
      exact = countFetch (fetchRule + fetchSrcLine);
      planted = countFetch ''src ? segs: "''${builtins.fetchTree lock.nodes.''${fetch segs}.locked}",'';
      commented = countFetch (
        builtins.concatStringsSep "\n" (
          map (l: commentMarker + " " + l) (
            builtins.filter builtins.isString (builtins.split "\n" (fetchRule + fetchSrcLine))
          )
        )
      );
      urltypo = countFetch (builtins.replaceStrings [ ".tar.gz" ] [ ".tar" ] fetchRule + fetchSrcLine);
    };
    expected = {
      exact = {
        fetchTree = 0;
        rule = 1;
        src = 1;
      };
      planted = {
        fetchTree = 1;
        rule = 0;
        src = 0;
      };
      commented = {
        fetchTree = 0;
        rule = 0;
        src = 0;
      };
      urltypo = {
        fetchTree = 0;
        rule = 0;
        src = 1;
      };
    };
  };

  # ★★★ C3: `fetch.locked` REFUSES BY NAME OUTSIDE ITS FORM, and never falls back to `fetchTree`.
  # HERMETIC: each fixture is refused before anything is fetched. A rule blind to a key would instead
  # try to download the all-zero revision, and the cell would red on the network.
  flake.tests.entry.test-fetch-locked-refuses-outside-its-form = {
    expr = {
      git = refusesFetch (
        builtins.removeAttrs githubNode [
          "owner"
          "repo"
        ]
        // {
          type = "git";
          url = "https://github.com/sini/gen-prelude";
        }
      );
      tarball = refusesFetch (
        builtins.removeAttrs githubNode [
          "owner"
          "repo"
        ]
        // {
          type = "tarball";
          url = "https://example.invalid/x.tar.gz";
        }
      );
      extraKey = refusesFetch (githubNode // { host = "ghe.example.invalid"; });
    };
    expected = {
      git = true;
      tarball = true;
      extraKey = true;
    };
  };

  # ★★★ C4: `fetch.locked` IS `fetchTree`, PATH FOR PATH, ON EVERY LOCKED NODE OF THIS LIBRARY'S OWN
  # LOCK. NOT HERMETIC, for the reason `…-forces-every-dependency` is not: it fetches every node. The
  # domain is the lock's node set minus its root, total by construction: `src` is a function over
  # paths in this lock, and the record's `deps` cannot enumerate what it reaches. A rule that always
  # throws passes C3 and reds here; one that names its store path differently reds every node.
  #
  # ★★ BOTH SIDES ARE COPIED by `builtins.path`, each under its own store-path name, never compared as
  # strings: under Determinate's lazy trees `fetchTree`'s string is a virtual path, and so is
  # `fetchTarball`'s on a store miss, and `==` reads a virtual path unequal to the very store path it
  # denotes. The copy is that store path on every evaluator, and keeping each side's own name keeps
  # the name in the identity.
  flake.tests.entry.test-fetch-locked-is-fetchTree-on-every-lock-node =
    let
      nodes = builtins.removeAttrs lock.nodes [ lock.root ];
      nameOf =
        p:
        builtins.head (
          builtins.match "${builtins.storeDir}/[^-]*-(.*)" (builtins.unsafeDiscardStringContext p)
        );
      copied =
        p:
        builtins.path {
          path = p;
          name = nameOf p;
        };
    in
    {
      expr = builtins.mapAttrs (
        _: n: copied (seam.fetch.locked n.locked) == copied (builtins.fetchTree n.locked)
      ) nodes;
      expected = builtins.mapAttrs (_: _: true) nodes;
    };
}
