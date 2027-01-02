# THE PER-PROCESS RUNNER. Evaluates each cell in `tests-process-cells.nix` in its OWN
# evaluator process and asserts on the exit status, the printed value, the spy's trace count and the
# evaluator's thunk count — gen-aspects' `ci/tests-process.nix` is the pattern. A count is evidence
# only for the evaluator that computed it, so as `apps.<system>.tests-process` it calls the
# `nix-instantiate` on PATH, and gen-harness's `ci --tests-process` runs it in every column of
# `evaluators.yml`. Locally:
#   nix develop ./ci --command ci --tests-process
#
# gen-merge and gen-schema are read off gen-aspects' own `inputs`, gen-types, gen-memo and gen-scope
# off gen-merge's: the edges `flake.lock` already records, so the plane adds no pin. gen-graph is the
# ci flake's own input, the instance `forward` is built on in every other plane.
{ inputs, ... }:
{
  perSystem =
    { pkgs, ... }:
    {
      apps.tests-process.program = pkgs.writeShellScriptBin "tests-process" (
        ''
          set -e
          # The tools the body calls, declared rather than ambient — and never an evaluator.
          export PATH=${
            pkgs.lib.makeBinPath [
              pkgs.coreutils
              pkgs.gnugrep
              pkgs.gnused
            ]
          }:$PATH
          export cells=${./tests-process-cells.nix} libSrc=${../lib} fixtureSrc=${./one-host-fixture.nix}
          export genPreludeSrc=${inputs.gen-prelude} genAlgebraSrc=${inputs.gen-algebra}
          export genScopeSrc=${inputs.gen-scope} genAspectsSrc=${inputs.gen-aspects}
          export genIdentitySrc=${inputs.gen-aspects.inputs.gen-identity}
          export genAspectsAlgebraSrc=${inputs.gen-aspects.inputs.gen-algebra}
          export genMergeSrc=${inputs.gen-aspects.inputs.gen-merge} genSchemaSrc=${inputs.gen-aspects.inputs.gen-schema}
          export genTypesSrc=${inputs.gen-aspects.inputs.gen-merge.inputs.gen-types}
          export genMemoSrc=${inputs.gen-aspects.inputs.gen-merge.inputs.gen-memo}
          export genGraphSrc=${inputs.gen-graph}
          export forwardFixtureSrc=${./forward-fixture.nix} nixpkgsSrc=${inputs.nixpkgs}
          # A fresh working directory per run (gen-harness `process-plane.nix`).
          TMPDIR=$(mktemp -d) out=$(mktemp)
          export TMPDIR out
          trap 'rm -rf "$TMPDIR" "$out"' EXIT
          cd "$TMPDIR"
          # The evaluator the cells run under, from this process and the binary they call.
          echo "evaluator: $(nix-instantiate --version | sed -n 1p)"
          # A thunk count is defined only for a serial run, so every cell below (`at`, whose statistics are a
          # command prefix) is serial. The options are resolved once (gen-harness `lib.serialEval`).
          # shellcheck disable=SC1091
          source ${inputs.gen-harness.lib.serialEval { inherit pkgs; }}
          serialEvalOptions "$(command -v nix-instantiate)" || {
            echo "tests-process: CONTROL FAILED: the serial options of $(command -v nix-instantiate) could not be resolved" >&2
            exit 2
          }
          echo "tests-process: serial options: ''${SERIAL_EVAL[*]:-(none)}"
        ''
        + ''
          export NIX_STATE_DIR=$TMPDIR/nix-state NIX_LOG_DIR=$TMPDIR/nix-log
          ran=0
          # The spy's trace label, generated fresh per run and never written down, so no text a cell
          # or a document carries can be mistaken for a firing.
          label="spy-$(head -c 12 /dev/urandom | od -An -tx1 | tr -d ' \n')"
          die() {
            echo "tests-process: FAILED at cell $1: $2" >&2
            exit 1
          }
          # THE BYTE INSTRUMENT (den-hoag-trbso). A cell's bytes are B = envs + list + sets + values +
          # symbols, each the `bytes` of its own object in the statistics file: the five-field attributed
          # bytes the hub's perf-bench gates. B counts what the evaluation allocated, so it is exact,
          # repeatable and linear at one element. gc.totalBytes is the allocator's figure, which moves in
          # blocks (+0 B for up to 896 B of real allocation; 262144 B blocks on Determinate) and read a
          # superset of work as 7712 B less on Determinate: it is printed as context, never compared.
          # B is per evaluator family: Lix counts no Value cells, and Determinate charges 32 B per symbol
          # where Nix and Lix charge its characters. So every byte pin below is written per family.
          case "$(nix-instantiate --version)" in
            *Lix*) fam=lix ;;
            *Determinate*) fam=determinate ;;
            *) fam=nix ;;
          esac
          # statField <cell> <file> <field>: leaves `fieldBytes`, the single `bytes` of the single object
          # named <field>. None, or more than one, is COULD NOT MEASURE, never a zero.
          statField() {
            local flat objs n
            flat=$(tr -d ' \n' < "$2")
            objs=$(printf '%s\n' "$flat" | grep -o "\"$3\":{[^{}]*}" || true)
            n=$(printf '%s' "$objs" | grep -c '^' || true)
            [ "$n" = 1 ] || die "$1" "could not measure: $n objects \"$3\" in the statistics, not one"
            fieldBytes=$(printf '%s\n' "$objs" | grep -o '"bytes":[0-9][0-9]*' || true)
            n=$(printf '%s' "$fieldBytes" | grep -c '^' || true)
            [ "$n" = 1 ] || die "$1" "could not measure: $n \"bytes\" in the statistics' \"$3\", not one"
            fieldBytes=''${fieldBytes#*:}
          }
          # statBytes <cell> <file> <family>: leaves `bytes` = B. Lix reports values.bytes = 0, and every
          # Lix pin was calibrated so; a Lix file that counts values, or another family's that does not,
          # is COULD NOT MEASURE. Leaves `totalBytes`, the allocator's figure, read unguarded ("absent").
          statBytes() {
            local f vb
            bytes=0
            for f in envs list sets values symbols; do
              statField "$1" "$2" "$f"
              bytes=$((bytes + fieldBytes))
              [ "$f" != values ] || vb=$fieldBytes
            done
            if [ "$3" = lix ]; then
              [ "$vb" = 0 ] \
                || die "$1" "could not measure: Lix began counting values ($vb B); every Lix byte bound was calibrated without them"
            else
              [ "$vb" != 0 ] \
                || die "$1" "could not measure: $3 reports values.bytes = 0, so its Value accounting is absent"
            fi
            totalBytes=$(sed -n 's/.*"totalBytes": *\([0-9][0-9]*\).*/\1/p' "$2")
            totalBytes=''${totalBytes:-absent}
          }
          # pinned <cell> <what> <reading> <Nix> <Lix> <Determinate>: an exact, two-sided byte pin, one per
          # family. A reading above its family's pin is a regression; one below it is a fall, and the pin
          # moves down to it, so no pin keeps slack an improvement left behind.
          pinned() {
            local want
            case "$fam" in
              lix) want=$5 ;;
              determinate) want=$6 ;;
              *) want=$4 ;;
            esac
            if [ "$3" -gt "$want" ]; then
              die "$1" "$2 rose to $3 B on $fam, pinned at $want B: a regression"
            fi
            if [ "$3" -lt "$want" ]; then
              die "$1" "$2 fell to $3 B on $fam, pinned at $want B: re-pin it to $3 B"
            fi
          }
          # at <arm> <n> <expected value>: runs one cell in its own process with the evaluator's
          # statistics on, and leaves `thunks`, `resolves`, `bytes` (B) and `totalBytes` set. Statistics that were not written
          # die as COULD NOT MEASURE, never read as a count.
          # evalCell <arm> <n> [<option> <value>]...: the plane's ONE evaluation site. One cell in its own process,
          # serial, with the evaluator's statistics on and its peak resident set (kB) read by GNU time; leaves
          # `rc`, `val`, the stderr file, the statistics file and `rss`.
          evalCell() {
            local a="$1" k="$2"
            shift 2
            rm -f "$TMPDIR/stats"
            rc=0
            val=$(NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats" ${pkgs.time}/bin/time -f '%M' -o "$TMPDIR/rss" \
              nix-instantiate "''${SERIAL_EVAL[@]}" --eval --strict --readonly-mode "$@" \
              --argstr arm "$a" \
              --argstr libSrc "$libSrc" \
              --argstr fixtureSrc "$fixtureSrc" \
              --argstr genPreludeSrc "$genPreludeSrc" \
              --argstr genIdentitySrc "$genIdentitySrc" \
              --argstr genGraphSrc "$genGraphSrc" \
              --argstr genAlgebraSrc "$genAlgebraSrc" \
              --argstr genScopeSrc "$genScopeSrc" \
              --argstr genTypesSrc "$genTypesSrc" \
              --argstr genMemoSrc "$genMemoSrc" \
              --argstr genMergeSrc "$genMergeSrc" \
              --argstr genSchemaSrc "$genSchemaSrc" \
              --argstr genAspectsSrc "$genAspectsSrc" \
              --argstr genAspectsAlgebraSrc "$genAspectsAlgebraSrc" \
              --argstr forwardFixtureSrc "$forwardFixtureSrc" \
              --argstr nixpkgsSrc "$nixpkgsSrc" \
              --argstr label "$label" \
              --argstr n "$k" \
              "$cells" 2> "$TMPDIR/err") || rc=$?
            ran=$((ran + 1))
            rss=$(tail -n 1 "$TMPDIR/rss")
            case "$rss" in
              "" | *[!0-9]*) die "$a" "n=$k: could not measure, no peak resident set read ('$rss')" ;;
            esac
          }
          at() {
            evalCell "$1" "$2"
            [ "$rc" -eq 0 ] || die "$1" "n=$2: expected exit 0, got $rc: $(grep error "$TMPDIR/err" | head -2)"
            [ "$val" = "$3" ] || die "$1" "n=$2: expected $3, got '$val'"
            [ -s "$TMPDIR/stats" ] || die "$1" "n=$2: could not measure, no statistics written"
            thunks=$(sed -n 's/.*"nrThunks": *\([0-9][0-9]*\).*/\1/p' "$TMPDIR/stats")
            [ -n "$thunks" ] || die "$1" "n=$2: could not measure, no nrThunks in the statistics"
            statBytes "$1" "$TMPDIR/stats" "$fam"
            resolves=$(grep -c "trace: $label\$" "$TMPDIR/err" || true)
          }

          # THE INSTRUMENT'S CELLS (den-hoag-trbso §3a.2, §3a.4), before any arm reads a byte.
          # bytes-reader-refuses: the reader over canned statistics, no evaluation. Each field's object
          # removed, one object twice, a Lix file counting values and a Nix file counting none each refuse
          # by name; the intact file under each family reads its sum, so the refusals are not the reader
          # failing on everything.
          canned() {
            local f b
            echo "{"
            for f in envs list sets symbols values; do
              [ "$f" != "$1" ] || continue
              case "$f" in
                envs) b=1000 ;;
                list) b=200 ;;
                sets) b=30 ;;
                symbols) b=4 ;;
                values) b=$3 ;;
              esac
              printf '  "%s": {\n    "bytes": %s,\n    "number": 7\n  },\n' "$f" "$b"
              [ "$f" != "$2" ] || printf '  "%s": {\n    "bytes": %s,\n    "number": 7\n  },\n' "$f" "$b"
            done
            printf '  "gc": {\n    "totalBytes": 99\n  }\n}\n'
          }
          # refusesStats <case> <family> <text>: the reader dies over $TMPDIR/canned, naming <text>.
          refusesStats() {
            if (statBytes bytes-reader-refuses "$TMPDIR/canned" "$2") 2> "$TMPDIR/refusal"; then
              die bytes-reader-refuses "$1: the reader read the file, it did not refuse"
            fi
            grep -qF -- "$3" "$TMPDIR/refusal" \
              || die bytes-reader-refuses "$1: the refusal does not name '$3': $(cat "$TMPDIR/refusal")"
          }
          canned - - 50000 > "$TMPDIR/canned"
          statBytes bytes-reader-refuses "$TMPDIR/canned" nix
          [ "$bytes" = 51234 ] || die bytes-reader-refuses "the intact file reads $bytes B under Nix, not 51234"
          canned - - 0 > "$TMPDIR/canned"
          statBytes bytes-reader-refuses "$TMPDIR/canned" lix
          [ "$bytes" = 1234 ] || die bytes-reader-refuses "the intact file reads $bytes B under Lix, not 1234"
          for f in envs list sets values symbols; do
            canned "$f" - 50000 > "$TMPDIR/canned"
            refusesStats "without $f" nix "could not measure: 0 objects \"$f\""
          done
          canned - list 50000 > "$TMPDIR/canned"
          refusesStats "list twice" nix "could not measure: 2 objects \"list\""
          canned - - 1 > "$TMPDIR/canned"
          refusesStats "Lix counting values" lix "Lix began counting values (1 B)"
          canned - - 0 > "$TMPDIR/canned"
          refusesStats "Nix counting no values" nix "nix reports values.bytes = 0"
          echo "bytes-reader-refuses: 8 refusals by name, the intact file read under Nix and Lix"

          # bytes-element: one planted element registers, exactly the family's element constant (one
          # Value cell and one list slot: 56 B on Nix and Determinate, 24 B on Lix, which counts no Value
          # cells). gc.totalBytes reads +0 B here on all three.
          at instrumentPlant 0 0; p0=$bytes p0t=$totalBytes
          at instrumentPlant 0 0; p0b=$bytes
          at instrumentPlant 1 1; pel=$((bytes - p0)) p1t=$totalBytes
          echo "bytes-element: $pel B for one planted element over B(0) = $p0 B (totalBytes $p0t -> $p1t)"
          [ "$pel" -gt 0 ] || die bytes-element "could not measure: one planted element reads $pel B"
          case "$fam" in
            lix) ec=24 ;;
            *) ec=56 ;;
          esac
          [ "$pel" = "$ec" ] || die bytes-element "one planted element reads $pel B on $fam, not its $ec B"
          # bytes-null: the same cell in two processes reads the same B exactly, so no reading below
          # carries a time, a PID or an address. Its discrimination is bytes-element firing in this run.
          [ "$p0b" = "$p0" ] || die bytes-null "one cell read $p0 B and $p0b B in two processes"
          echo "bytes-null: B(0) = $p0 B in two processes"
          # bytes-linear: B(n) - B(0) = n times the element, at n = 64 and 128. Monotone alone would pass
          # gc.totalBytes on this fixture (+512 -> +5440 on Nix); exactly linear does not.
          at instrumentPlant 64 64; p64=$((bytes - p0)) p64t=$totalBytes
          at instrumentPlant 128 128; p128=$((bytes - p0)) p128t=$totalBytes
          echo "bytes-linear: $p64 / $p128 B at n = 64 / 128 (totalBytes $p64t / $p128t)"
          [ "$p64" = $((64 * pel)) ] && [ "$p128" = $((128 * pel)) ] \
            || die bytes-linear "B is not linear in the planted list: $p64 / $p128 B at n = 64 / 128, element $pel B"
          # bytes-pin: the plant at n = 64 under the exact, two-sided pin every byte arm below uses; one
          # element over it must die as a rise, one under it as a fall.
          ipn=3584 ipl=1536 ipd=3584
          pinned bytes-pin "the plant at n = 64" "$p64" "$ipn" "$ipl" "$ipd"
          at instrumentPlant 63 63; p63=$((bytes - p0))
          at instrumentPlant 65 65; p65=$((bytes - p0))
          [ "$p63" = $((p64 - pel)) ] && [ "$p65" = $((p64 + pel)) ] \
            || die bytes-pin "n = 63 / 65 read $p63 / $p65 B, not one element under and over $p64 B"
          if (pinned bytes-pin "the plant at n = 65" "$p65" "$ipn" "$ipl" "$ipd") 2> "$TMPDIR/refusal"; then
            die bytes-pin "a reading one element over the pin passed ($p65 B)"
          fi
          grep -qF "rose to $p65 B" "$TMPDIR/refusal" || die bytes-pin "n = 65 did not die as a rise: $(cat "$TMPDIR/refusal")"
          if (pinned bytes-pin "the plant at n = 63" "$p63" "$ipn" "$ipl" "$ipd") 2> "$TMPDIR/refusal"; then
            die bytes-pin "a reading one element under the pin passed ($p63 B)"
          fi
          grep -qF "fell to $p63 B" "$TMPDIR/refusal" || die bytes-pin "n = 63 did not die as a fall: $(cat "$TMPDIR/refusal")"
          echo "bytes-pin: $p64 B at n = 64 holds its pin; n = 65 ($p65 B) dies as a rise, n = 63 ($p63 B) as a fall"
          # bytes-symbol: one fresh name registers, through symbols.bytes, which B sums and the four-field
          # sum does not: 2 B for its two characters on Nix and Lix, a flat 32 B on Determinate. A name the
          # process had already interned would read 0 there, so freshness is checked first, by name.
          at instrumentSymbols 0 0; y0=$bytes
          statField bytes-symbol "$TMPDIR/stats" symbols; ys0=$fieldBytes
          at instrumentSymbols 1 1; ys=$((bytes - y0))
          statField bytes-symbol "$TMPDIR/stats" symbols; dsym=$((fieldBytes - ys0))
          echo "bytes-symbol: $ys B for one fresh name, $dsym B of it symbols.bytes"
          case "$fam" in
            lix) yc=90 sc=2 ;;
            determinate) yc=200 sc=32 ;;
            *) yc=170 sc=2 ;;
          esac
          [ "$dsym" = "$sc" ] \
            || die bytes-symbol "fixture name not fresh: symbols.bytes moved $dsym B, not $sc B on $fam; the name the fixture interns is already interned in this process"
          [ "$ys" = "$yc" ] || die bytes-symbol "one fresh name reads $ys B on $fam, not its $yc B"

          # One host's artifact resolves the same number of times at every fleet
          # size. Forcing every node's order reads 2 per node.
          at one 1 '[ "a" ]'; t1=$thunks r1=$resolves
          at one 4 '[ "a" ]'; r4=$resolves
          at one 16 '[ "a" ]'; t16=$thunks r16=$resolves
          echo "one-host-resolves: $r1 / $r4 / $r16 at n = 1 / 4 / 16"
          [ "$r1" -gt 0 ] || die one-host-resolves "could not measure: the spy never fired at n = 1"
          [ "$r4" = "$r1" ] && [ "$r16" = "$r1" ] \
            || die one-host-resolves "resolve calls grow with the fleet: $r1 / $r4 / $r16 at n = 1 / 4 / 16"

          # G1b: one host's read costs the membership floor plus at most 20 thunks per host, the
          # figure measured on all three evaluators after the shared facts (the unshared reach read
          # 1,200 per host, the first shared cut 60).
          at members 1 1; m1=$thunks
          at members 16 16; m16=$thunks
          s=$(((t16 - t1) - (m16 - m1)))
          echo "one-host-slope: $s thunks above the membership floor over 15 hosts ($t1 / $t16 read, $m1 / $m16 floor)"
          [ "$s" -gt 0 ] || die one-host-slope "could not measure: no cost above the floor ($t1 / $t16, $m1 / $m16)"
          [ "$s" -le $((15 * 20)) ] \
            || die one-host-slope "one host's read costs more than 20 thunks per host above the floor: $s over 15 hosts"

          # Read one projected class with a handed relation. The producer's row names are the floor.
          rowSlope() {
            local arm="$1" expected="$2" limit="$3" prev=0 k read floor calls first=0 step priorRead priorFloor
            for k in 16 64 128; do
              at "$arm" "$k" "$expected"; read=$thunks; calls=$resolves
              at "$arm"Floor "$k" "$k"; floor=$thunks
              echo "$arm: n=$k read=$read floor=$floor resolves=$calls"
              [ "$calls" -gt 0 ] || die "$arm" "projection resolve spy did not fire"
              [ "$first" = 0 ] && first=$calls
              [ "$calls" = "$first" ] || die "$arm" "one class's resolve calls grew to $calls from $first"
              if [ "$prev" -gt 0 ]; then
                step=$((read - priorRead - floor + priorFloor))
                [ "$step" -gt 0 ] && [ "$step" -le $((limit * (k - prev))) ] \
                  || die "$arm" "projection cost over the row-name floor: $step thunks over n=$prev..$k, limit $limit per receiver"
              fi
              prev=$k priorRead=$read priorFloor=$floor
            done
          }
          rowSlope rowStatic '[ "x" ]' 10
          rowSlope rowShared '[ "y" ]' 89

          # The precise realized extent reads every receiver's class even for a single artifact.
          at oneWithInstances 16 '[ "a" ]'; tr16=$thunks
          at oneWithInstances 64 '[ "a" ]'; tr64=$thunks
          at oneWithInstances 128 '[ "a" ]'; tr128=$thunks
          echo "one-host-realize-with-instances: $tr16 / $tr64 / $tr128 thunks at n = 16 / 64 / 128"
          [ $((tr64 - tr16)) = $((1794 * 48)) ] && [ $((tr128 - tr64)) = $((1794 * 64)) ] \
            || die one-host-realize-with-instances "expected 1794 thunks per receiver, measured $((tr64 - tr16)) / $((tr128 - tr64)) over 48 / 64"

          # G1c: the three-member arm, a static reach that is a union: the resolve count flat, and at
          # most 43 thunks per host above its floor (measured on all three evaluators).
          at one3 1 '[ "a" "b" "c" ]'; u1=$thunks q1=$resolves
          at one3 4 '[ "a" "b" "c" ]'; q4=$resolves
          at one3 16 '[ "a" "b" "c" ]'; u16=$thunks q16=$resolves
          echo "three-member-resolves: $q1 / $q4 / $q16 at n = 1 / 4 / 16"
          [ "$q1" -gt 0 ] || die three-member-resolves "could not measure: the spy never fired at n = 1"
          [ "$q4" = "$q1" ] && [ "$q16" = "$q1" ] \
            || die three-member-resolves "resolve calls grow with the fleet: $q1 / $q4 / $q16 at n = 1 / 4 / 16"
          at members3 1 1; k1=$thunks
          at members3 16 16; k16=$thunks
          s3=$(((u16 - u1) - (k16 - k1)))
          echo "three-member-slope: $s3 thunks above the membership floor over 15 hosts"
          [ "$s3" -gt 0 ] || die three-member-slope "could not measure: no cost above the floor ($u1 / $u16, $k1 / $k16)"
          [ "$s3" -le $((15 * 43)) ] \
            || die three-member-slope "one host's read costs more than 43 thunks per host above the floor: $s3 over 15 hosts"
          # The same arm with one named value in an aspect no host includes: a host that reaches no named
          # value pays nothing for one existing (den-hoag-3i3et Part C), so the bound is three-member-slope's.
          at one3Unrelated 1 '[ "a" "b" "c" ]'; nu1=$thunks
          at one3Unrelated 16 '[ "a" "b" "c" ]'; nu16=$thunks
          at members3Unrelated 1 1; ku1=$thunks
          at members3Unrelated 16 16; ku16=$thunks
          su=$(((nu16 - nu1) - (ku16 - ku1)))
          echo "three-member-slope-unrelated-named: $su thunks above the membership floor over 15 hosts"
          [ "$su" -gt 0 ] || die three-member-slope-unrelated-named "could not measure: no cost above the floor ($nu1 / $nu16, $ku1 / $ku16)"
          [ "$su" -le $((15 * 43)) ] \
            || die three-member-slope-unrelated-named "one host's read costs more than 43 thunks per host above the floor: $su over 15 hosts"
          # And with one every host reaches, once: Part C's flat price per host that reaches a named value
          # is recorded here, not bounded (the spec's figure is 900 over 15 hosts on Nix 2.35).
          at one3Reached 1 '[ "a" "b" "c" "v" ]'; nr1=$thunks
          at one3Reached 16 '[ "a" "b" "c" "v" ]'; nr16=$thunks
          at members3Reached 1 1; kr1=$thunks
          at members3Reached 16 16; kr16=$thunks
          sr=$(((nr16 - nr1) - (kr16 - kr1)))
          echo "three-member-slope-reached-named: $sr thunks above the membership floor over 15 hosts"
          [ "$sr" -gt 0 ] || die three-member-slope-reached-named "could not measure: no cost above the floor ($nr1 / $nr16, $kr1 / $kr16)"
          # Part C's price for a host that reaches a named value is 18 thunks over the unnamed 42 (60 per host,
          # measured on all three evaluators); bounded at 62 per host.
          rcap=62
          [ "$sr" -le $((15 * rcap)) ] \
            || die three-member-slope-reached-named "a host that reaches a named value costs more than $rcap thunks per host above the floor: $sr over 15 hosts"
          # n copies of one named value in one guard are ordered without a version comparison: the guard
          # instances are sorted once, each key built once (den-hoag-3i3et Part C). The reviewed Part A
          # sorted every applied item by `compareVersions`, 7937 calls at n = 1000. Read from the
          # evaluator's primop counts (NIX_COUNT_CALLS); `sort` firing is the control that they were written.
          # n hosts, each with its own nested named copies and a guard (the spec's size3). The bound is on what the
          # total grows by from 10 to 20 hosts: the growth, not the ratio of the two totals. The total grows
          # faster than the hosts do, so a saving that is flat, or the same per host, lowers both totals and still
          # raises the ratio, and a ratio refuses a library that got cheaper.
          # Each bound is the growth measured, with no margin, since thunk counts are deterministic:
          # 4883617 - 1951725 = 2931892, equal on Nix and Determinate. Lix counts about 4% more here and has its
          # own: 5078809 - 2029797 = 3049012. The ruling, that what the named copies add grows at most 2.2 times
          # per doubling, allows 3158864 on Nix and Determinate, so the measured growth is inside it; it has no
          # figure on Lix.
          at nestedCopies 10 260; z1=$thunks
          at nestedCopies 20 520; z2=$thunks
          [ "$z1" -gt 0 ] || die nested-copies "could not measure: no thunks at n = 10"
          zg=$((z2 - z1))
          echo "nested-copies: the fleet's read grows by $zg thunks from 10 to 20 hosts ($z1 / $z2 thunks)"
          [ "$zg" -gt 0 ] || die nested-copies "could not measure: the read does not grow from 10 to 20 hosts ($z1 / $z2 thunks)"
          case "$(nix-instantiate --version)" in
            *Lix*) zcap=3049012 ;;
            *) zcap=2931892 ;;
          esac
          [ "$zg" -le "$zcap" ] \
            || die nested-copies "the fleet's read grows by more than $zcap thunks from 10 to 20 hosts: $zg ($z1 / $z2 thunks)"
          export NIX_COUNT_CALLS=1
          at callsOneGuard 1000 1002
          unset NIX_COUNT_CALLS
          sorts=$(grep -o '"sort": *[0-9][0-9]*' "$TMPDIR/stats" | grep -o '[0-9][0-9]*$' || true)
          [ -n "$sorts" ] && [ "$sorts" -gt 0 ] \
            || die calls-one-guard "could not measure: no primop counts in the statistics (no sort call read)"
          cv=$(grep -o '"compareVersions": *[0-9][0-9]*' "$TMPDIR/stats" | grep -o '[0-9][0-9]*$' || true)
          echo "calls-one-guard: ''${cv:-0} compareVersions calls at n = 1000 copies in one guard ($sorts sort calls, $thunks thunks)"
          [ "''${cv:-0}" = 0 ] || die calls-one-guard "n copies in one guard ran compareVersions $cv times at n = 1000"

          # The whole fleet's read costs at most 511 thunks per host above its floor on
          # every segment of four sizes, so the bound holds flat in n (measured on all three evaluators).
          # It pins `keyCategory cnf` bound once per `projectNodes`: re-entering gen-aspects' cnf door per
          # key per item read 759.
          ceil=511
          prev=
          for n in 2 4 8 16; do
            at every "$n" "$n"; e=$thunks
            at members "$n" "$n"; f=$thunks
            if [ -n "$prev" ]; then
              d=$(((e - pe) - (f - pf))) dn=$((n - prev))
              echo "fleet-per-host: $((d / dn)) thunks per host above the floor over n = $prev..$n ($pe / $e read, $pf / $f floor)"
              [ "$d" -gt 0 ] || die fleet-per-host "could not measure: no cost above the floor over n = $prev..$n"
              [ "$d" -le $((ceil * dn)) ] \
                || die fleet-per-host "the fleet's read costs more than $ceil thunks per host above the floor: $d over n = $prev..$n"
            fi
            prev=$n pe=$e pf=$f
          done

          # Every route check runs once per route, in its bucket's memo,
          # so `forward` costs the same per route however wide the bucket. Checked per read it read
          # quadratic (16844 thunks per route over 16..64). Thunks are bounded per route by one flat
          # ceiling on both segments, 1..16 and 16..64 (the `fleet-per-host` form), measured on all three
          # evaluators. The k = 64 endpoint sits on a one-time step at k = 63 -> 64 (about +8700 thunks,
          # present before the memo too): it is part of 16..64's figure, not a slope to chase. Bytes are
          # pinned on both segments, exactly and per family: the difference of the two readings, never a
          # floored quotient, which would pass any change up to the divisor.
          at width 1 1; wt1=$thunks wb1=$bytes wx1=$totalBytes
          at width 16 16; wt16=$thunks wb16=$bytes wx16=$totalBytes
          at width 64 64; wt64=$thunks wb64=$bytes wx64=$totalBytes
          ta=$(((wt16 - wt1) / 15)) tb=$(((wt64 - wt16) / 48)) wba=$((wb16 - wb1)) wbb=$((wb64 - wb16))
          echo "forward-width: $ta / $tb thunks per route over k = 1..16 / 16..64, $wba / $wbb B over 1..16 / 16..64 ($((wba / 15)) / $((wbb / 48)) per route; $wt1 / $wt16 / $wt64 thunks; totalBytes $wx1 / $wx16 / $wx64)"
          [ "$ta" -gt 0 ] && [ "$wba" -gt 0 ] && [ "$wbb" -gt 0 ] \
            || die forward-width "could not measure: no cost per route ($wt1 / $wt16 thunks, $wb1 / $wb16 / $wb64 B)"
          [ "$ta" -le 1400 ] && [ "$tb" -le 1400 ] \
            || die forward-width "a route costs more thunks as the bucket widens than bounded: $ta / $tb over k = 1..16 / 16..64"
          pinned forward-width "B over k = 1..16" "$wba" 635465 331161 638256
          pinned forward-width "B over k = 16..64" "$wbb" 2426272 1274192 2434864

          # A W1 hop carries its source's received set by reference, so a target's read costs
          # the same per hop however deep the relay (first slice section 2.10, "linear in relay depth").
          # Re-materialised per hop it read quadratic (1874 / 2793 thunks per hop over 16..32 / 32..64 on Nix).
          # Section 2.10 is amended for one class only: a W1 route whose placement reads `captured` (or a `ref`
          # that may resolve there) owes d(d+1)/2 (instance, hop) placement resolutions, each able to refuse
          # or regroup, so it is quadratic by the semantics (its module count only where the resolved values
          # differ). Merge points and closures where two routes select from one cell keep the claim: their
          # cost above linear is an owed defect, not a carve-out. This chain is outside that class.
          # Thunks are bounded per hop by one flat ceiling on both segments; bytes over 32..64 are pinned per
          # family.
          at depth 1 1; dt1=$thunks
          at depth 16 16; dt16=$thunks
          at depth 32 32; dt32=$thunks db32=$bytes dx32=$totalBytes
          at depth 64 64; dt64=$thunks db64=$bytes dx64=$totalBytes
          da=$(((dt32 - dt16) / 16)) dc=$(((dt64 - dt32) / 32)) dbd=$((db64 - db32))
          echo "forward-depth: $da / $dc thunks per hop over d = 16..32 / 32..64, $dbd B over 32..64 ($((dbd / 32)) per hop; $dt1 / $dt16 / $dt32 / $dt64 thunks; totalBytes $dx32 / $dx64)"
          [ "$da" -gt 0 ] && [ "$dbd" -gt 0 ] || die forward-depth "could not measure: no cost per hop ($dt16 / $dt32 thunks, $db32 / $db64 B)"
          [ "$da" -le 1300 ] && [ "$dc" -le 1300 ] \
            || die forward-depth "a hop costs more thunks as the relay deepens than bounded: $da / $dc over d = 16..32 / 32..64"
          pinned forward-depth "B over d = 32..64" "$dbd" 2108320 1164768 2112992
          # Growth: bytes per hop at d = 512..1024 stay within 8% of 32..64, so a carriage that copies its
          # source's items into each cell (thunk-flat, bytes growing with the items carried) reds here
          # though it passes the bounds above. Cross-multiplied, so nothing is floored: 512..1024 is 16
          # times as many hops as 32..64.
          at depth 512 512; db512=$bytes dx512=$totalBytes
          at depth 1024 1024; db1024=$bytes dx1024=$totalBytes
          dbg=$((db1024 - db512))
          echo "forward-depth-growth: $dbg B over d = 512..1024 against $dbd over 32..64 ($((dbg / 512)) / $((dbd / 32)) per hop; totalBytes $dx512 / $dx1024)"
          [ "$dbg" -gt 0 ] || die forward-depth "could not measure: no bytes over d = 512..1024 ($db512 / $db1024)"
          pinned forward-depth "B over d = 512..1024" "$dbg" 33684676 18619588 33763328
          [ $((dbg * 32 * 100)) -le $((dbd * 512 * 108)) ] \
            || die forward-depth "a hop's bytes grow with the relay's depth: $dbg B over d = 512..1024 against $dbd B over 32..64, more than 8% per hop"

          # A merge point carries its sources by reference too, so a target's read costs the same
          # per level however deep the merges (first slice section 2.10 keeps the claim for merge points). Two
          # classes, each re-materialising the received set per route per level before: twins (two routes
          # selecting one cell alike, the tree test read them as shared) read 2941 / 4127 thunks per level over
          # 16..32 / 32..64 on Nix, and a merge through distinct relay cells 12570 / 21426. Thunks are bounded
          # per level by one flat ceiling on both segments; bytes over 32..64 are pinned per family.
          at ladder 1 1; lt1=$thunks
          at ladder 16 16; lt16=$thunks
          at ladder 32 32; lt32=$thunks lb32=$bytes lx32=$totalBytes
          at ladder 64 64; lt64=$thunks lb64=$bytes lx64=$totalBytes
          la=$(((lt32 - lt16) / 16)) lc=$(((lt64 - lt32) / 32)) lbd=$((lb64 - lb32))
          echo "forward-ladder: $la / $lc thunks per level over d = 16..32 / 32..64, $lbd B over 32..64 ($((lbd / 32)) per level; $lt1 / $lt16 / $lt32 / $lt64 thunks; totalBytes $lx32 / $lx64)"
          [ "$la" -gt 0 ] && [ "$lbd" -gt 0 ] || die forward-ladder "could not measure: no cost per level ($lt16 / $lt32 thunks, $lb32 / $lb64 B)"
          [ "$la" -le 2000 ] && [ "$lc" -le 2000 ] \
            || die forward-ladder "a twin merge level costs more thunks as the ladder deepens than bounded: $la / $lc over d = 16..32 / 32..64"
          pinned forward-ladder "B over d = 32..64" "$lbd" 2922720 1592032 2931712
          # Growth, as forward-depth's: bytes per level at d = 512..1024 within 15% of 32..64. A carriage that
          # copies the source's items into each twin reds here.
          at ladder 512 512; lb512=$bytes lx512=$totalBytes
          at ladder 1024 1024; lb1024=$bytes lx1024=$totalBytes
          lbg=$((lb1024 - lb512))
          echo "forward-ladder-growth: $lbg B over d = 512..1024 against $lbd over 32..64 ($((lbg / 512)) / $((lbd / 32)) per level; totalBytes $lx512 / $lx1024)"
          [ "$lbg" -gt 0 ] || die forward-ladder "could not measure: no bytes over d = 512..1024 ($lb512 / $lb1024)"
          pinned forward-ladder "B over d = 512..1024" "$lbg" 50177830 27182886 50316064
          [ $((lbg * 32 * 100)) -le $((lbd * 512 * 115)) ] \
            || die forward-ladder "a twin merge level's bytes grow with the ladder's depth: $lbg B over d = 512..1024 against $lbd B over 32..64, more than 15% per level"
          at mergeDepth 1 1; mt1=$thunks
          at mergeDepth 16 16; mt16=$thunks
          at mergeDepth 32 32; mt32=$thunks mb32=$bytes mx32=$totalBytes
          at mergeDepth 64 64; mt64=$thunks mb64=$bytes mx64=$totalBytes
          ma=$(((mt32 - mt16) / 16)) mc=$(((mt64 - mt32) / 32)) mbd=$((mb64 - mb32))
          echo "forward-merge-depth: $ma / $mc thunks per level over d = 16..32 / 32..64, $mbd B over 32..64 ($((mbd / 32)) per level; $mt1 / $mt16 / $mt32 / $mt64 thunks; totalBytes $mx32 / $mx64)"
          [ "$ma" -gt 0 ] && [ "$mbd" -gt 0 ] || die forward-merge-depth "could not measure: no cost per level ($mt16 / $mt32 thunks, $mb32 / $mb64 B)"
          [ "$ma" -le 5000 ] && [ "$mc" -le 5000 ] \
            || die forward-merge-depth "a distinct-cell merge level costs more thunks as the merges deepen than bounded: $ma / $mc over d = 16..32 / 32..64"
          pinned forward-merge-depth "B over d = 32..64" "$mbd" 7388264 4074360 7410408
          # The same merge with every merge route carrying a path (`importsAt [ "sub" ]`), so the
          # target is neither tree-shaped nor flat-placed and its read takes the path-context walk. It is held to
          # forward-merge-depth's thunk ceiling and, as a law, to no more bytes over 32..64 than forward-merge-depth
          # reads in this run; its bytes have their own pin. Read through `level (receivedFilled …)` it was
          # quadratic: 12808 / 23536 thunks and 2618288 bytes per level over 16..32 / 32..64 on Nix.
          at mergePath 1 1; pt1=$thunks
          at mergePath 16 16; pt16=$thunks
          at mergePath 32 32; pt32=$thunks pb32=$bytes px32=$totalBytes
          at mergePath 64 64; pt64=$thunks pb64=$bytes px64=$totalBytes
          pa=$(((pt32 - pt16) / 16)) pc=$(((pt64 - pt32) / 32)) pbd=$((pb64 - pb32))
          echo "forward-merge-path: $pa / $pc thunks per level over d = 16..32 / 32..64, $pbd B over 32..64 ($((pbd / 32)) per level; $pt1 / $pt16 / $pt32 / $pt64 thunks; totalBytes $px32 / $px64)"
          [ "$pa" -gt 0 ] && [ "$pbd" -gt 0 ] || die forward-merge-path "could not measure: no cost per level ($pt16 / $pt32 thunks, $pb32 / $pb64 B)"
          [ "$pa" -le 5000 ] && [ "$pc" -le 5000 ] \
            || die forward-merge-path "a path-carrying merge level costs more thunks as the merges deepen than bounded: $pa / $pc over d = 16..32 / 32..64"
          pinned forward-merge-path "B over d = 32..64" "$pbd" 4979272 2644120 5015592
          [ "$pbd" -le "$mbd" ] \
            || die forward-merge-path "a path-carrying merge level costs more bytes than a distinct-cell one: $pbd against $mbd B over d = 32..64"

          # A relay read at depth ends in a value or a named refusal, never the evaluator's
          # `max-call-depth exceeded`. `forward` fills a target's carriage memos source first, in the order of
          # gen-graph's rooted lowlink run, so each memo entry finds its sources already forced and costs one
          # frame however deep the relay. Before that, each read cost 5 to 13 frames per hop and every arm
          # below aborted at d = 4096 under the default `max-call-depth` of 10000.
          # deep <arm> <d> <M>: `evalCell` under `max-call-depth` M.
          deep() {
            evalCell "$1" "$2" --option max-call-depth "$3"
          }
          # passes <arm> <d> <M>: exit 0 with the depth as the value.
          passes() {
            deep "$1" "$2" "$3"
            [ "$rc" -eq 0 ] || die "$1" "d=$2 under max-call-depth $3: expected exit 0, got $rc: $(grep error "$TMPDIR/err" | tail -1)"
            [ "$val" = "$2" ] || die "$1" "d=$2: expected $2, got '$val'"
          }
          # refuses <arm> <d> <M> <text>: a non-zero exit whose stderr holds the refusal's exact text, and no
          # depth abort.
          refuses() {
            deep "$1" "$2" "$3"
            [ "$rc" -ne 0 ] || die "$1" "d=$2: expected the refusal, the read exited 0 with '$val'"
            if grep -q 'max-call-depth exceeded' "$TMPDIR/err"; then
              die "$1" "d=$2 under max-call-depth $3: the read aborted on the stack, not on its refusal"
            fi
            grep -qF "error: $4" "$TMPDIR/err" || die "$1" "d=$2: the refusal's text is not '$4': $(grep error "$TMPDIR/err" | tail -1)"
          }
          # overflows <arm> <d> <M>: the control. A non-zero exit on the evaluator's depth abort, so the
          # instrument can see an overflow at that M.
          overflows() {
            deep "$1" "$2" "$3"
            [ "$rc" -ne 0 ] && grep -q 'max-call-depth exceeded' "$TMPDIR/err" \
              || die "$1" "d=$2 under max-call-depth $3: the control did not overflow (rc $rc), so a pass here measures nothing"
          }
          refusing="gen-delivery: forward: route t0/h0: placement segment { scope = \"nope\"; }: the scope bindings have no 'nope'"
          keyRefusing() {
            echo "gen-delivery: forward: route t$(($1 - 1))/q$(($1 - 1)): selects instance [\"t0\",\"c\",\"nope\"], which source cell c.t$(($1 - 1)) neither declares nor receives"
          }
          duplicate="gen-delivery: forward: target c.t1: duplicate route t0/h0 (2 declarations: fixture:h0, fixture:h0)"

          # forward-relay-stack: every relay class at d = 4096 under the default max-call-depth.
          for a in depth ladder mergeDepth occRelay shortcutDag captureFoot; do passes "$a" 4096 10000; done
          # forward-relay-refuses-by-name: each refusing class reaches its name at d = 4096.
          refuses refusingRelay 4096 10000 "$refusing"
          refuses refusingKeyRelay 4096 10000 "$(keyRefusing 4096)"
          refuses duplicateRelay 4096 10000 "$duplicate"
          # its control: the d-deep non-tail recursion overflows at 12000 under 10000 and passes at 4096.
          overflows twinCtl 12000 10000
          passes twinCtl 4096 10000
          echo "forward-relay-stack: 6 classes pass and 3 refuse by name at d = 4096 under max-call-depth 10000; twinCtl overflows at 12000"
          # forward-relay-flat: the same arms and the every-target walk at d = 512 under M_F, the largest least
          # max-call-depth any of them needs plus 32 (99 on Determinate, 82 on Nix, 81 on Lix, all at
          # occRelay). The control's least is about d itself (518-520): at 512 it overflows under M_F, where its
          # foldl' twin passes. A relay paying even one frame per hop would need M_F + 512.
          mf=131
          for a in depth ladder mergeDepth occRelay shortcutDag captureFoot checkRelay; do passes "$a" 512 "$mf"; done
          refuses refusingRelay 512 "$mf" "$refusing"
          refuses refusingKeyRelay 512 "$mf" "$(keyRefusing 512)"
          refuses duplicateRelay 512 "$mf" "$duplicate"
          overflows twinCtl 512 "$mf"
          passes twinFold 512 "$mf"
          echo "forward-relay-flat: 7 classes pass and 3 refuse by name at d = 512 under max-call-depth $mf; twinCtl overflows there"
          # forward-relay-memory: a list-level fault at the foot carries its failed probe as data, so the peak
          # resident set grows no faster than the relay. A catch per memo step over a thrown chain read 142 MB ->
          # 1.45 GB over d = 256 -> 1024 on Nix; this construction reads x1.4-x1.7.
          refuses duplicateRelay 256 100000 "$duplicate"; r256=$rss
          refuses duplicateRelay 1024 100000 "$duplicate"; r1024=$rss
          echo "forward-relay-memory: duplicateRelay peak RSS $r256 -> $r1024 kB over d = 256 -> 1024"
          [ "$r256" -gt 0 ] || die forward-relay-memory "could not measure: no resident set at d = 256"
          [ "$r1024" -lt $((4 * r256)) ] \
            || die forward-relay-memory "the peak resident set grows faster than the relay: $r256 -> $r1024 kB over d = 256 -> 1024"

          # THE ORDER BOUNDS (den-hoag-zln6g §3a), stated before measurement and applied to thunks and
          # bytes separately, per shape and size, never averaged. Node `h` reads a chain or a shared
          # diamond of n = 1, 4, 16, 64; node `p` is a poisoned second receiver every arm must leave
          # unread (any read of it refuses, so exit 0 is the poison's check).
          #   default = explicit shortlex: one discipline, the same counts exactly, and no DFS.
          #   requested <= shortlex at the projection spine and class length.
          #   requested <= shortlex + one DFS for the forced aligned lists, the allowance being one
          #   forced gen-graph `expandPreorder` over the already-forced roots and successor lists
          #   (`dfs` minus `lists`); a missing or non-positive allowance is a failure.
          #   requested runs exactly one `expandPreorder` and no order query: fewer resolves than shortlex.
          dfsOf() { dfs=$(grep -c "trace: $label-dfs\$" "$TMPDIR/err" || true); }
          for shape in chain diamond; do
            for k in 1 4 16 64; do
              if [ "$shape" = chain ]; then v=$((k + 1)); else v=$((k + 2)); fi
              for read in spine forced; do
                at "order-$shape-$read-default" "$k" "$v"; dt=$thunks db=$bytes; dfsOf; dd=$dfs
                at "order-$shape-$read-shortlex" "$k" "$v"; st=$thunks sb=$bytes sr=$resolves; dfsOf; sd=$dfs
                at "order-$shape-$read-preorder" "$k" "$v"; pt=$thunks pb=$bytes pr=$resolves; dfsOf; pd=$dfs
                [ "$dt" = "$st" ] || die "order-$shape-$read" "n=$k: the default is not shortlex: $dt against $st thunks"
                [ "$dd" = 0 ] && [ "$sd" = 0 ] || die "order-$shape-$read" "n=$k: the declared order ran a DFS ($dd / $sd)"
                if [ "$read" = spine ]; then
                  [ "$pt" -le "$st" ] && [ "$pb" -le "$sb" ] \
                    || die "order-$shape-spine" "n=$k: requested costs more than shortlex: $pt / $st thunks, $pb / $sb bytes"
                  echo "order-$shape-spine: n=$k requested $pt / $pb, shortlex $st / $sb (thunks / bytes)"
                else
                  [ "$pd" = 1 ] || die "order-$shape-forced" "n=$k: requested ran $pd DFS walks, not one"
                  [ "$pr" -lt "$sr" ] || die "order-$shape-forced" "n=$k: requested ran an order query: $pr resolves against shortlex's $sr"
                  at "order-$shape-lists" "$k" "$v"; lt=$thunks lb=$bytes lx=$totalBytes
                  at "order-$shape-dfs" "$k" "$v"; at_=$((thunks - lt)) ab=$((bytes - lb))
                  [ "$at_" -gt 0 ] \
                    || die "order-$shape-forced" "n=$k: could not measure: no positive DFS allowance ($at_ thunks, $ab bytes)"
                  [ "$pt" -le $((st + at_)) ] \
                    || die "order-$shape-forced" "n=$k: requested exceeds shortlex plus one DFS: $pt / $st + $at_ thunks"
                  # The byte allowance is the difference of two processes' B, read on every evaluator. The
                  # dfs arm does a superset of the lists arm's work, so its B is larger by construction;
                  # gc.totalBytes read it 7712 B smaller on Determinate (the diamond at n = 1, 451 thunks).
                  [ "$ab" -gt 0 ] \
                    || die "order-$shape-forced" "n=$k: could not measure: no positive DFS byte allowance ($ab bytes)"
                  [ "$pb" -le $((sb + ab)) ] \
                    || die "order-$shape-forced" "n=$k: requested exceeds shortlex plus one DFS: $pb / $sb + $ab bytes"
                  echo "order-$shape-forced: n=$k requested $pt / $pb, shortlex $st / $sb, allowance $at_ / $ab (thunks / bytes; lists / dfs totalBytes $lx / $totalBytes)"
                fi
              done
            done
          done

          evalCell project-with-dead 0 --option abort-on-warn true
          [ "$rc" -eq 0 ] && [ "$val" = 1 ] || die project-with-dead "expected a single reached module, got $rc $val"
          if grep -Fq 'gen-aspects: nested aspect(s)' "$TMPDIR/err"; then
            die project-with-dead "projection ran the lint"
          fi
          evalCell inspect-dead 0 --option abort-on-warn true
          grep -Fq 'gen-aspects: nested aspect(s) `other/deep`' "$TMPDIR/err" || die inspect-dead "missing explicit dead-nested warning"
          if [ "$rc" -eq 0 ]; then
            # Evaluators without builtins.warn use the trace fallback.
            grep -Fq 'trace: evaluation warning:' "$TMPDIR/err" || die inspect-dead "warning did not abort"
            [ "$val" = '[ "other/deep" ]' ] || die inspect-dead "wrong dead node"
          else
            grep -Fq 'abort-on-warn' "$TMPDIR/err" || die inspect-dead "unexpected abort"
          fi
          # later-number: a copy's number waits for a comparison that fails. Nothing catches the failure, and the
          # text beside it names both values and the ways out. Its control, one of them: with names of their own
          # nothing is compared and the number is said.
          cells=${./.}/tests-process-later-number.nix
          evalCell later-number 0
          [ "$rc" -ne 0 ] || die later-number "expected the comparison to fail, the read exited 0 with '$val'"
          grep -qF "gen-delivery test: the leaf was compared" "$TMPDIR/err" \
            || die later-number "it failed otherwise: $(grep error "$TMPDIR/err" | tail -1)"
          grep -qF "gen-delivery: membershipGraph: node 'h': the number of a copy of 'q' depends on whether two copies of 'p' are one, and comparing those failed. Bind the value of 'p' once and include it twice, or give the two different names, or make what they hold readable." "$TMPDIR/err" \
            || die later-number "the failure does not name what waits for it"
          evalCell later-number-two-names 0
          [ "$rc" -eq 0 ] && [ "$val" = '"q2 2"' ] || die later-number-two-names "expected q2 2, got $rc $val"
          echo "later-number: the failure names both values; with two names the number is said"
          # nested-repeat: n derivations of one output path, each inside the last, below a cut. The host has one,
          # and each level costs what the last one did. A place derived for a repeat from another derived one
          # has no end: the heap is bounded here, so that run fails instead of taking the memory of its host.
          for k in 8 16 32; do
            GC_MAXIMUM_HEAP_SIZE=1000000000 at nested-repeat "$k" 1
            eval "nested$k=$thunks"
          done
          echo "nested-repeat: $nested8 / $nested16 / $nested32 thunks at 8 / 16 / 32 levels"
          # shellcheck disable=SC2154
          [ $((nested32 - nested16)) -le $((3 * (nested16 - nested8))) ] \
            || die nested-repeat "the cost grows faster than the nesting: $nested8 -> $nested16 -> $nested32 thunks"
          # cut-includes: where something is cut, a receiver of sixteen includes by name pays 16 thunks for the question
          # whether any is a copy, and one of sixteen by value the walk that says whose body each has. cut-fired is the
          # same where a function of each receiver leads to the list, as with the users of a host: one host that cuts, and
          # up to 64 users of it who each reach 17 includes by name, pays 21 thunks and 960 bytes a user (Nix). cut-own
          # is a function that lists the aspects itself, and the question costs no thunk for each of them. Exact.
          for pin in includes-name:29832:59664 includes-value:36424:72848 fired-name:38291:76579 fired-value:56067:112131 own-name:42819:85635; do
            IFS=: read -r way low high <<<"$pin"
            at "cut-$way" 8 127; c8=$thunks; b8=$bytes
            at "cut-$way" 16 255; c16=$thunks; b16=$bytes
            at "cut-$way" 32 511; c32=$thunks
            echo "cut-$way: $((c16 - c8)) thunks and $((b16 - b8)) bytes for 8 more receivers and $((c32 - c16)) for 16 (pins $low and $high)"
            [ $((c16 - c8)) = "$low" ] && [ $((c32 - c16)) = "$high" ] \
              || die "cut-$way" "expected $low thunks for 8 more receivers and $high for 16, measured $((c16 - c8)) and $((c32 - c16))"
          done
          # member-orders: hosts with one member set share its static facts in whatever order each lists them, where no
          # aspect is in reach both as a copy and otherwise.
          # The 1700 are the turned lists of the cell itself, and one question of each member that only another order asks:
          # whether it leads to a copy. RED, 4200 more, where a list is the key and not its set.
          at member-orders 32 512; oneOrder=$thunks
          at member-orders-rotated 32 512
          echo "member-orders: $oneOrder thunks for 16 hosts in one order, $thunks with each in its own"
          [ "$thunks" -le $((oneOrder + 1700)) ] \
            || die member-orders "hosts that list the same members in another order share nothing: $thunks thunks against $oneOrder"
          # grow: one more aspect costs a host what the last one did, in bytes too: no walk copies what it has gathered.
          # RED where a walk keeps its keys in a set of its own and adds each one to it.
          for way in flat-name flat-value chain-name chain-value; do
            [ "''${way%-*}" = flat ] && more=1 || more=0
            for read in plain instances cut; do
              # a chain below a cut is not among them: what a cut holds for each place is as it was
              [ "$read" = cut ] && [ "$way" != flat-value ] && continue
              for k in 48 96 192; do
                at "grow-$way-$read" "$k" "$((k + more))"
                eval "grow$k=$bytes"
              done
              # shellcheck disable=SC2154
              echo "grow-$way-$read: $((grow96 - grow48)) bytes from 48 to 96 and $((grow192 - grow96)) from 96 to 192"
              # shellcheck disable=SC2154
              [ $((grow192 - grow96)) -le $((2 * (grow96 - grow48))) ] \
                || die "grow-$way-$read" "an aspect costs more the more there are: $grow48 / $grow96 / $grow192 bytes at 48 / 96 / 192"
            done
          done
          # 0/0 is a false pass: the runner must have executed every evaluation above.
          [ "$ran" = "216" ] || die runner "expected 216 evaluations, ran $ran"
          echo "tests-process: 62 cells, every exit read unpiped, every count read" > $out
        ''
        + ''
          cat "$out"
        ''
      );
    };
}
