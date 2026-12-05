{
  description = "gen-delivery — the delivery-class realization surface: the projection that discovers declared delivery classes per node and the fold that hands each class's collected content to its target-owned terminal";

  # DECLARED, NOT APPLIED (owner-ruled Arm A, 2026-09-16: `den-hoag-4dfsv` §4.2). The library still
  # takes its substrate — the record algebra and the aspect layer that owns the key-category
  # declaration — as INJECTED VALUES constructed inside the consumer's own evaluation, which is the
  # gen↔gen boundary rule's shape: only plain data crosses. What changes is which artefact this
  # flake's OWN pin source is: `gen-algebra` and `gen-aspects` are now declared root inputs, so
  # `nix flake lock` has a root lock to write and the standalone entry (`default.nix`) has a pin
  # source that is not `ci/flake.lock` — ADR-0037's amendment forecloses staying there. Declaring is
  # not applying: the ruling's ground is that all three ADR-0037-open members already publish their
  # root UNAPPLIED, so a declared input is read by nothing but `nix flake lock` — no substrate is
  # pinned on a consumer's behalf, and gen-prelude, gen-algebra, gen-assemble and gen-program still
  # ship the SAME unapplied-output shape this member does.
  #
  # The test runner lives in ./ci, which is a separate flake.
  #
  # ★ THE FLAKE OUTPUT IS THE ROOT, PUBLISHED UNAPPLIED. `./.` and `./lib` were two independent
  # constructions of one value and so free to disagree; there is ONE construction site now, and the
  # two entry paths differ only in who supplies the arguments. Publishing the root unapplied is what
  # lets the consumer supply every argument rather than dropping the edge through to this
  # repository's own root lock on the flake path. The hub applies this output verbatim
  # (`(input "gen-delivery").lib { algebra; aspects; }`), so an APPLIED output here would abort every
  # hub evaluation with `attempt to call something which is not a function but a set`.
  #
  # `gen-prelude` is the third declared input, and it is declared on the same terms: the closed doors
  # (`project`, `realize`) take its shared `checkOptions`/`checkRequired` from an injected `prelude`
  # value (den-hoag-7gp66 P1), so it is an edge of this library the hub's library-graph check reads
  # here, and a pin `nix flake lock` writes — never a value this flake applies.
  inputs = {
    gen-algebra.url = "github:sini/gen-algebra";
    gen-aspects.url = "github:sini/gen-aspects";
    gen-prelude.url = "github:sini/gen-prelude";
    gen-scope.url = "github:sini/gen-scope";
    gen-scope.inputs.gen-algebra.follows = "gen-algebra";
    # gen-graph: `forward`'s route-graph reachability and cyclic set are its algorithms (ADR-0009).
    # gen-scope reaches it too, so it follows this one: the standalone entry holds one instance. Its
    # only input is gen-prelude, so no cycle forms (ADR-0037).
    gen-graph.url = "github:sini/gen-graph";
    gen-graph.inputs.gen-prelude.follows = "gen-prelude";
    gen-scope.inputs.gen-graph.follows = "gen-graph";
    # gen-identity: the one minting authority (ADR-0034), read by `forward` for its path-context ids
    # (den-hoag-sqsru). gen-scope and gen-aspects follow it, so the identity this library's own
    # formal receives is the instance those two read; gen-aspects' gen-schema and gen-merge's gen-types
    # still reach their own copies, which is harmless here: a context id never leaves `forward`.
    gen-identity.url = "github:sini/gen-identity";
    gen-scope.inputs.gen-identity.follows = "gen-identity";
    gen-aspects.inputs.gen-identity.follows = "gen-identity";
  };

  outputs = _: {
    lib = import ./.;
  };
}
