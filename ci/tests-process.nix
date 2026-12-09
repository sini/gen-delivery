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
          export g1FixtureSrc=${./g1-fixture.nix}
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
          # at <arm> <n> <expected value>: runs one cell in its own process with the evaluator's
          # statistics on, and leaves `thunks` and `resolves` set. Statistics that were not written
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
              --argstr g1FixtureSrc "$g1FixtureSrc" \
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
            bytes=$(sed -n 's/.*"totalBytes": *\([0-9][0-9]*\).*/\1/p' "$TMPDIR/stats")
            [ -n "$bytes" ] || die "$1" "n=$2: could not measure, no gc.totalBytes in the statistics"
            resolves=$(grep -c "trace: $label\$" "$TMPDIR/err" || true)
          }

          # den-hoag-ien5k G1a: one host's artifact resolves the same number of times at every fleet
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

          # den-hoag-9z993 G1: the whole fleet's read costs at most 511 thunks per host above its floor on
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

          # den-hoag-lrnaw, den-hoag-in23c: every route check runs once per route, in its bucket's memo,
          # so `forward` costs the same per route however wide the bucket. Checked per read it read
          # quadratic (16844 thunks per route over 16..64). Thunks are bounded per route by one flat
          # ceiling on both segments, 1..16 and 16..64 (the `fleet-per-host` form); bytes over 16..64 only
          # (Determinate allocates in blocks too coarse for 1..16), each bound measured on all three
          # evaluators. The k = 64 endpoint sits on a one-time step at k = 63 -> 64 (about +8700 thunks,
          # present before the memo too): it is part of 16..64's figure, not a slope to chase. Determinate's
          # byte bound leaves two 262144 B blocks over its figure, since its per-route bytes move by a
          # block between neighbouring k.
          at width 1 1; wt1=$thunks wb1=$bytes
          at width 16 16; wt16=$thunks wb16=$bytes
          at width 64 64; wt64=$thunks wb64=$bytes
          ta=$(((wt16 - wt1) / 15)) tb=$(((wt64 - wt16) / 48)) bb=$(((wb64 - wb16) / 48))
          echo "forward-width: $ta / $tb thunks per route over k = 1..16 / 16..64, $bb bytes over 16..64 ($wt1 / $wt16 / $wt64 thunks)"
          [ "$ta" -gt 0 ] && [ "$bb" -gt 0 ] || die forward-width "could not measure: no cost per route ($wt1 / $wt16 thunks, $wb16 / $wb64 bytes)"
          [ "$ta" -le 1400 ] && [ "$tb" -le 1400 ] \
            || die forward-width "a route costs more thunks as the bucket widens than bounded: $ta / $tb over k = 1..16 / 16..64"
          # Bytes per route differ by evaluator family as much as the defect does, so each has its own.
          case "$(nix-instantiate --version)" in
            *Lix*) bmax=109500 ;;
            *Determinate*) bmax=85000 ;;
            *) bmax=101000 ;;
          esac
          [ "$bb" -le "$bmax" ] \
            || die forward-width "a route costs more bytes as the bucket widens than bounded: $bb over k = 16..64, bound $bmax"

          # den-hoag-92bpu: a W1 hop carries its source's received set by reference, so a target's read costs
          # the same per hop however deep the relay (first slice section 2.10, "linear in relay depth").
          # Re-materialised per hop it read quadratic (1874 / 2793 thunks per hop over 16..32 / 32..64 on Nix).
          # Section 2.10 is amended for one class only: a W1 route whose placement reads `captured` (or a `ref`
          # that may resolve there) owes d(d+1)/2 (occurrence, hop) placement resolutions, each able to refuse
          # or regroup, so it is quadratic by the semantics (its module count only where the resolved values
          # differ). Merge points and closures where two routes select from one cell keep the claim: their
          # cost above linear is an owed defect, not a carve-out. This chain is outside that class.
          # Thunks are bounded per hop by one flat ceiling on both segments; bytes over 32..64, per evaluator
          # family, each bound measured on all three evaluators.
          at depth 1 1; dt1=$thunks
          at depth 16 16; dt16=$thunks
          at depth 32 32; dt32=$thunks db32=$bytes
          at depth 64 64; dt64=$thunks db64=$bytes
          da=$(((dt32 - dt16) / 16)) dc=$(((dt64 - dt32) / 32)) dbb=$(((db64 - db32) / 32))
          echo "forward-depth: $da / $dc thunks per hop over d = 16..32 / 32..64, $dbb bytes over 32..64 ($dt1 / $dt16 / $dt32 / $dt64 thunks)"
          [ "$da" -gt 0 ] && [ "$dbb" -gt 0 ] || die forward-depth "could not measure: no cost per hop ($dt16 / $dt32 thunks, $db32 / $db64 bytes)"
          [ "$da" -le 1300 ] && [ "$dc" -le 1300 ] \
            || die forward-depth "a hop costs more thunks as the relay deepens than bounded: $da / $dc over d = 16..32 / 32..64"
          case "$(nix-instantiate --version)" in
            *Lix*) dbmax=100000 ;;
            *Determinate*) dbmax=80000 ;;
            *) dbmax=95000 ;;
          esac
          [ "$dbb" -le "$dbmax" ] \
            || die forward-depth "a hop costs more bytes as the relay deepens than bounded: $dbb over d = 32..64, bound $dbmax"
          # Growth: bytes per hop at d = 512..1024 stay within 8% of 32..64, so a carriage that copies its
          # source's items into each cell (thunk-flat, bytes growing with the items carried) reds here
          # though it passes the bounds above: measured 1.152 / 1.152 on Nix / Lix against 1.005 / 1.005
          # for the reference carriage. Not read on Determinate: its block allocator moves this ratio more
          # than the defect does (1.114 reference, 1.097 copying).
          at depth 512 512; db512=$bytes
          at depth 1024 1024; db1024=$bytes
          dbg=$(((db1024 - db512) / 512))
          echo "forward-depth-growth: $dbg bytes per hop over d = 512..1024, $dbb over 32..64"
          [ "$dbg" -gt 0 ] || die forward-depth "could not measure: no bytes per hop over d = 512..1024 ($db512 / $db1024)"
          case "$(nix-instantiate --version)" in
            *Determinate*) ;;
            *)
              [ $((dbg * 100)) -le $((dbb * 108)) ] \
                || die forward-depth "a hop's bytes grow with the relay's depth: $dbg over d = 512..1024 against $dbb over 32..64, more than 8%"
              ;;
          esac

          # den-hoag-wk4in: a merge point carries its sources by reference too, so a target's read costs the same
          # per level however deep the merges (first slice section 2.10 keeps the claim for merge points). Two
          # classes, each re-materialising the received set per route per level before: twins (two routes
          # selecting one cell alike, the tree test read them as shared) read 2941 / 4127 thunks per level over
          # 16..32 / 32..64 on Nix, and a merge through distinct relay cells 12570 / 21426. Thunks are bounded
          # per level by one flat ceiling on both segments; bytes over 32..64, per evaluator family, each bound
          # measured on all three evaluators.
          at ladder 1 1; lt1=$thunks
          at ladder 16 16; lt16=$thunks
          at ladder 32 32; lt32=$thunks lb32=$bytes
          at ladder 64 64; lt64=$thunks lb64=$bytes
          la=$(((lt32 - lt16) / 16)) lc=$(((lt64 - lt32) / 32)) lbb=$(((lb64 - lb32) / 32))
          echo "forward-ladder: $la / $lc thunks per level over d = 16..32 / 32..64, $lbb bytes over 32..64 ($lt1 / $lt16 / $lt32 / $lt64 thunks)"
          [ "$la" -gt 0 ] && [ "$lbb" -gt 0 ] || die forward-ladder "could not measure: no cost per level ($lt16 / $lt32 thunks, $lb32 / $lb64 bytes)"
          [ "$la" -le 2000 ] && [ "$lc" -le 2000 ] \
            || die forward-ladder "a twin merge level costs more thunks as the ladder deepens than bounded: $la / $lc over d = 16..32 / 32..64"
          case "$(nix-instantiate --version)" in
            *Lix*) lbmax=140000 ;;
            *Determinate*) lbmax=130000 ;;
            *) lbmax=135000 ;;
          esac
          [ "$lbb" -le "$lbmax" ] \
            || die forward-ladder "a twin merge level costs more bytes as the ladder deepens than bounded: $lbb over d = 32..64, bound $lbmax"
          # Growth, as forward-depth's: bytes per level at d = 512..1024 within 15% of 32..64. A carriage that
          # copies the source's items into each twin (thunk-lighter than the reference) reads 1.270 / 1.266 on
          # Nix / Lix against 1.072 / 1.073. Not read on Determinate (its block allocator; 0.918 reference).
          at ladder 512 512; lb512=$bytes
          at ladder 1024 1024; lb1024=$bytes
          lbg=$(((lb1024 - lb512) / 512))
          echo "forward-ladder-growth: $lbg bytes per level over d = 512..1024, $lbb over 32..64"
          [ "$lbg" -gt 0 ] || die forward-ladder "could not measure: no bytes per level over d = 512..1024 ($lb512 / $lb1024)"
          case "$(nix-instantiate --version)" in
            *Determinate*) ;;
            *)
              [ $((lbg * 100)) -le $((lbb * 115)) ] \
                || die forward-ladder "a twin merge level's bytes grow with the ladder's depth: $lbg over d = 512..1024 against $lbb over 32..64, more than 15%"
              ;;
          esac
          at mergeDepth 1 1; mt1=$thunks
          at mergeDepth 16 16; mt16=$thunks
          at mergeDepth 32 32; mt32=$thunks mb32=$bytes
          at mergeDepth 64 64; mt64=$thunks mb64=$bytes
          ma=$(((mt32 - mt16) / 16)) mc=$(((mt64 - mt32) / 32)) mbb=$(((mb64 - mb32) / 32))
          echo "forward-merge-depth: $ma / $mc thunks per level over d = 16..32 / 32..64, $mbb bytes over 32..64 ($mt1 / $mt16 / $mt32 / $mt64 thunks)"
          [ "$ma" -gt 0 ] && [ "$mbb" -gt 0 ] || die forward-merge-depth "could not measure: no cost per level ($mt16 / $mt32 thunks, $mb32 / $mb64 bytes)"
          [ "$ma" -le 5000 ] && [ "$mc" -le 5000 ] \
            || die forward-merge-depth "a distinct-cell merge level costs more thunks as the merges deepen than bounded: $ma / $mc over d = 16..32 / 32..64"
          case "$(nix-instantiate --version)" in
            *Lix*) mbmax=350000 ;;
            *Determinate*) mbmax=260000 ;;
            *) mbmax=340000 ;;
          esac
          [ "$mbb" -le "$mbmax" ] \
            || die forward-merge-depth "a distinct-cell merge level costs more bytes as the merges deepen than bounded: $mbb over d = 32..64, bound $mbmax"
          # The same merge with every merge route carrying a path (`importsAt [ "sub" ]`), so the
          # target is neither tree-shaped nor flat-placed and its read takes the path-context walk. It is held to
          # forward-merge-depth's own bounds. Read through `level (receivedFilled …)` it was quadratic: 12808 /
          # 23536 thunks and 2618288 bytes per level over 16..32 / 32..64 on Nix.
          at mergePath 1 1; pt1=$thunks
          at mergePath 16 16; pt16=$thunks
          at mergePath 32 32; pt32=$thunks pb32=$bytes
          at mergePath 64 64; pt64=$thunks pb64=$bytes
          pa=$(((pt32 - pt16) / 16)) pc=$(((pt64 - pt32) / 32)) pbb=$(((pb64 - pb32) / 32))
          echo "forward-merge-path: $pa / $pc thunks per level over d = 16..32 / 32..64, $pbb bytes over 32..64 ($pt1 / $pt16 / $pt32 / $pt64 thunks)"
          [ "$pa" -gt 0 ] && [ "$pbb" -gt 0 ] || die forward-merge-path "could not measure: no cost per level ($pt16 / $pt32 thunks, $pb32 / $pb64 bytes)"
          [ "$pa" -le 5000 ] && [ "$pc" -le 5000 ] \
            || die forward-merge-path "a path-carrying merge level costs more thunks as the merges deepen than bounded: $pa / $pc over d = 16..32 / 32..64"
          [ "$pbb" -le "$mbmax" ] \
            || die forward-merge-path "a path-carrying merge level costs more bytes as the merges deepen than bounded: $pbb over d = 32..64, bound $mbmax"

          # den-hoag-xwcy6: a relay read at depth ends in a value or a named refusal, never the evaluator's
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
            echo "gen-delivery: forward: route t$(($1 - 1))/q$(($1 - 1)): selects occurrence [\"t0\",\"c\",\"nope\"], which source cell c.t$(($1 - 1)) neither declares nor receives"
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

          # den-hoag-9z993 A1, g1-per-node: every host's classes and element ids in a projection of n hosts
          # (`g1-fixture.nix`, over an UNSPIED gen-scope). `projectNodes` binds each `scope.resolve` once, and
          # gen-scope's `resolve opts` holds the automaton, so every receiver walks one automaton per
          # resolution. Thunks per host are held under one ceiling per shape and evaluator family on every
          # segment of n = 125, 500, 1000, 2000, so the bound holds flat in n; bytes per host over 1000..2000
          # under a bound per shape and family, and within 8% of 125..500. Each figure was measured on all
          # three evaluators; a byte bound is the measured figure rounded up to the next 1000, plus 1000. With
          # gen-scope building the automaton per walk (s1 / s2 / s3 read 3,285 / 5,526 / 3,949 on Nix), or with
          # `projectNodes` re-applying a resolution per receiver (reach +319, order +62, static +31 on s3, which
          # alone keys `staticResolve`: s1 and s2 put every host on the per-node strata), it reds here. The
          # value is the read's digest, the same at every revision since this cell was built.
          for g in s1:125:ba31442a74fe99b265debbf28d85ad27373800ce8265aa0353e1eab2e90c28f7 \
            s1:500:f6f117eec2f0f8e3210844f84096729f8dcd431b5629211bc94e5a7386977338 \
            s1:1000:de85eade4c6e2446d34ecc138e93f3f09e9a3162b84613ac07d343252091d3a8 \
            s1:2000:fcfd8978a80108fbdac95ebf52006cba9b1c1646bc8eefb740dc8559d61fcc9d \
            s2:125:610bcca316aed5062489c3faf73abd4c54e29bae9a82cff5b1501858a38e7c71 \
            s2:500:59d3b9671013abd8638decc232bb63d94a83817a8c2f210ef85d9d800e0124ce \
            s2:1000:2c96e7d9c3c57298346960605f2c9ae0eef1dd29232e62451c257d755befa850 \
            s2:2000:340f1b82c69987fa606161327f3239d17b757b45584a4da589ee03720c5e94a8 \
            s3:125:716bb4253a09eb1436dfceab273d4cfa1088b335adc25d14404dd840bb87825b \
            s3:500:c720c65b51e7c41ea8097b8f710517d7577a6a5cb7b6b3f4ac5e4aa01c334828 \
            s3:1000:b4e1f83f4f9c6b2482dddbde9b4cfcac4a20df8a0ae2f9b28a831cb0d300a483 \
            s3:2000:2c8154a2ba5dd7594c4120d69b736f035a3e30d001578717a8203a2d2fbb086e; do
            gs=''${g%%:*} rest=''${g#*:}
            gn=''${rest%%:*} gd=''${rest#*:}
            # <shape>: thunk ceiling, byte bound (Nix, Determinate, Lix).
            case "$gs:$(nix-instantiate --version)" in
              s1:*Lix*) tc=2954 bc=203000 ;;
              s1:*Determinate*) tc=2930 bc=163000 ;;
              s1:*) tc=2930 bc=166000 ;;
              s2:*Lix*) tc=5195 bc=355000 ;;
              s2:*Determinate*) tc=5171 bc=290000 ;;
              s2:*) tc=5171 bc=296000 ;;
              s3:*Lix*) tc=3035 bc=206000 ;;
              s3:*Determinate*) tc=3035 bc=172000 ;;
              s3:*) tc=3035 bc=175000 ;;
            esac
            at "g1-$gs" "$gn" "\"$gd\""
            [ "$gn" = 125 ] && prev=
            if [ -n "$prev" ]; then
              d=$((thunks - pt)) db=$((bytes - pb)) dn=$((gn - prev))
              echo "g1-per-node: $gs $((d / dn)) thunks, $((db / dn)) bytes per host over n = $prev..$gn"
              [ "$d" -gt 0 ] && [ "$db" -gt 0 ] || die "g1-$gs" "could not measure: no cost per host over n = $prev..$gn"
              [ "$d" -le $((tc * dn)) ] || die "g1-$gs" "a host costs more than $tc thunks: $d over n = $prev..$gn"
              [ "$prev" = 125 ] && b0=$((db / dn))
              if [ "$gn" = 2000 ]; then
                [ "$db" -le $((bc * dn)) ] || die "g1-$gs" "a host costs more than $bc bytes: $db over n = 1000..2000"
                [ $((db * 100)) -le $((b0 * dn * 108)) ] \
                  || die "g1-$gs" "a host's bytes grow with the fleet: $((db / dn)) over n = 1000..2000 against $b0 over 125..500, more than 8%"
              fi
            fi
            prev=$gn pt=$thunks pb=$bytes
          done

          # g1-no-escape: the projection's own record, every value forced and serialised, so no bound
          # resolution (a function) escapes `projectNodes` into it. The value is its digest.
          at g1-escape 4 '"d172f7db8b58f89da506acaad36fad162c414142aa4c9673273e39f65cf4ae5c"'

          # 0/0 is a false pass: the runner must have executed every evaluation above.
          [ "$ran" = "79" ] || die runner "expected 79 evaluations, ran $ran"
          echo "tests-process: 16 cells, every exit read unpiped, every count read" > $out
        ''
        + ''
          cat "$out"
        ''
      );
    };
}
