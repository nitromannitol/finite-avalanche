# Sandpile avalanches in two dimensions are finite

[![CI](https://github.com/nitromannitol/finite-avalanche/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/finite-avalanche/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/finite-avalanche/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/finite-avalanche/actions/workflows/comparator.yml)

A Lean 4 formalization of the paper

> Ahmed Bou-Rabee,
> [*Sandpile avalanches in two dimensions are finite*](https://arxiv.org/abs/2610.13940),
> arXiv:2610.13940.

In the abelian sandpile on the plane lattice `ℤ²`, a site with four or more grains topples, and one
added grain can start an avalanche of topplings. Athreya and Járai asked whether such an avalanche
is almost surely finite. The paper shows that it is, and that the avalanche has a radius with a
logarithmic tail.

All 17 numbered statements of the paper are proved in Lean, the main theorem among them. Every
result of other works that the proofs use is proved in Lean as well. So Theorem 1.1 holds in Lean
with no hypothesis at all.

## The paper

In the abelian sandpile on `ℤ²`, each site holds a number of grains. A site with at least four
grains *topples*: it sends one grain to each of its four neighbours. A sandpile is *stable* when
no site can topple, and adding grains to a stable sandpile starts an *avalanche* of topplings.

On the box `[−N, N]²`, with grains sent off the box lost, the sandpile has a stationary law.
Athreya and Járai showed that these laws converge as `N → ∞` to a law `μ` on sandpiles of `ℤ²`,
and asked whether adding one grain at the origin causes only finitely many topplings. Járai and
Redig proved this in dimensions `d ≥ 3`. The paper proves it in dimension two, with a tail bound
on the *radius* `ρ` of the avalanche, the largest distance from the origin of a site that topples.

**Theorem 1.1.** For `μ`-almost every sandpile `η`, the sandpile `η + δ₀` stabilizes after
finitely many topplings. There are universal constants `a > 0` and `C < ∞` such that
`μ(ρ > M) ≤ C (log(M + 2))^(−a)` for every `M ≥ 0`.

The other sixteen numbered statements are the steps of the proof. The proof splits an avalanche
into *waves*, one for each toppling of the origin. It bounds the probability of a large avalanche by
the expected inverse of `𝓛_N`, a count of edges in a uniform spanning tree of the box `[−N, N]²`.
It then shows, with electrical network estimates at many scales, that `𝓛_N` is usually large.

## The main theorem in Lean

Theorem 1.1 is `FiniteAvalanchesCurrent.RegisteredPast.Main.finite_avalanches_origin`, in
[`FiniteAvalanchesCurrent/RegisteredPast/Main.lean`](FiniteAvalanchesCurrent/RegisteredPast/Main.lean).
It has no hypotheses.

```lean
theorem FiniteAvalanchesCurrent.RegisteredPast.Main.finite_avalanches_origin :
    (∀ᵐ η ∂(FullInteger.sourceLaw : Measure (Site2 → ℤ)),
      ∃ w : List Site2, RawFull.Stabilizes η (oneGrain (0 : Site2)) w) ∧
    ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ, ∀ R : ℝ, 0 ≤ R →
      (FullInteger.sourceLaw : Measure (Site2 → ℤ)).real
        {η | ENNReal.ofReal R < extendedCount (FullInteger.radius η (0 : Site2))} ≤
        C * Real.rpow (Real.log (R + 2)) (-a)
```

How to read the statement:

- `FullInteger.sourceLaw` is the law `μ`, a probability measure on all integer fields `ℤ² → ℤ`.
- `RawFull.Stabilizes η (oneGrain 0) w` says that `w` is a finite sequence of legal topplings after
  which `η + δ₀` is stable.
- `FullInteger.radius η 0` is the largest `ℓ∞` distance from the origin of a site that topples, and
  `∞` when `η + δ₀` does not stabilize.

## All numbered results

| Paper | Lean declaration | Content |
| --- | --- | --- |
| Theorem 1.1 | `FiniteAvalanchesCurrent.RegisteredPast.Main.finite_avalanches_origin` | Avalanches are finite, and the radius has a logarithmic tail. |
| Lemma 2.1 | `FiniteAvalanchesCurrent.HeldBurning.held_burning` | Burning with held vertices, and the pasts in the uniform spanning tree. |
| Lemma 2.2 | `FiniteAvalanches.Paper.CurrentSource.global_monotonicity` | Monotonicity of the forest laws `ν_{A,Γ}` with two root sets. |
| Proposition 3.1 | `FiniteAvalanches.Paper.RegisteredPast.FullInteger.reciprocal_reduction_limsup` | A bound on the avalanche radius by `E[𝓛_N⁻¹]`. |
| Proposition 3.2 | `FiniteAvalanches.Paper.CurrentSource.forest_reciprocal_cofinite` | A negative power of the logarithm bounds `E[𝓛⁻¹]`. |
| Lemma 3.3 | `FiniteAvalanches.Paper.Current.finite_conditional_extended_contact_law` | The conditional law of `𝓛_N` given the subtree spanned by the marked vertices. |
| Lemma 4.1 | `FiniteAvalanchesCurrent.Punctured.inverse_waves` | The vertices that topple in a wave. |
| Lemma 4.2 | `FiniteAvalanchesCurrent.Punctured.outflow` | The outflow count of waves. |
| Lemma 4.3 | `FiniteAvalanches.Paper.Revision4498.past_outside_origin_box_bound` | The tail of the past of a vertex. |
| Proposition 5.1 | `FiniteAvalanches.Wilson.Lattice.CurrentForestJoint.local_and_revealed` | The lower bound at one scale. |
| Proposition 5.2 | `FiniteAvalanches.Electrical.Source.Reference.reference_moment_current` | The mean and variance of `𝓛_{H₀}` in the reference network. |
| Lemma 6.1 | `FiniteAvalanchesFrozen.NeedlePathV5.needle_path` | The needle path. |
| Lemma 6.2 | `FiniteAvalanches.Wilson.Lattice.CurrentForestJoint.local_and_revealed` | The bound with revealed roots. |
| Lemma 7.1 | `FiniteAvalanches.Electrical.Plane.SourceLattice.ReferenceMoment.boundary_means` | Conjugate Green differences and the means of the boundary edges. |
| Lemma 7.2 | `FiniteAvalanches.Electrical.Source.pair_contact_current` | The pair-contact formula for `E[I_i I_j]`. |
| Lemma 7.3 | `FiniteAvalanches.Electrical.CurrentSourceRoots.arc_variance_expectations` | The variance bound along the boundary arc. |
| Lemma 7.4 | `FiniteAvalanches.Electrical.CurrentSourceRoots.split_estimate_expectations` | The split estimate for the grounded Green function. |

Proposition 5.1 and Lemma 6.2 are proved as one declaration, so that they share the constant `ε`,
as in the paper. [`CORRESPONDENCE.md`](CORRESPONDENCE.md) links each declaration to its file and to
the lines of the paper it states.

The proofs use 22 results of other works. Among them are the existence of the law `μ`
(Athreya and Járai), the one-ended uniform spanning tree of `ℤ²` and the Beurling estimate.
Two more registered results, Wilson's theorem on a finite network and ray-seeded Wilson sampling
on `ℤ²`, are not used by the proofs. All 24 are proved in Lean, in
[`FiniteAvalanches/External/`](FiniteAvalanches/External/).
[`audit/trusted-inputs.json`](audit/trusted-inputs.json) records each with its source and the
module that proves it, and marks the 22 that the proofs use.
[`CORRESPONDENCE.md`](CORRESPONDENCE.md) notes where a proof takes a different route from the
source.

## Scope

- **The model.** Sandpiles are integer fields on `ℤ²`. The law `μ` is a probability measure on all
  of `ℤ² → ℤ`, and Theorem 1.1 quantifies over every integer field, not only the stable ones.
  Toppling sequences are finite lists of legal topplings.
- **Quantifiers.** The constants `a` and `C` of Theorem 1.1 are chosen once, before every threshold
  `M ≥ 0`, as printed.
- **Electrical networks.** Networks keep every copy of a parallel edge, and energies sum over these
  copies. The voltage between two terminal sets is defined when the terminals are distinct;
  [`docs/electrical-voltage.md`](docs/electrical-voltage.md) describes the domain.
- **Finite wired boxes.** One exponent and one constant bound the probability that the radius exceeds `R` by
  `C (log (R + 2))⁻ᵃ` under the uniform recurrent law of every wired box, for all real
  `R ≥ 0`. The radius is that of the complete legal wired avalanche.
  [FiniteRadiusTail.lean](FiniteAvalanches/Paper/Current/FiniteRadiusTail.lean)
- **Not formalized.** The figures and the survey of related work are not formalized.

## Checking the proofs

- **No `sorry`.** This is Lean's marker for an unproved step. The library has none, and it declares no axiom. The comparator challenge
  [`FiniteAvalanchesAudit/MainOrigin/Challenge.lean`](FiniteAvalanchesAudit/MainOrigin/Challenge.lean)
  contains one intentional `sorry`, which the solution proves.
- **Standard axioms only.** [`PublicVerification/Axioms.lean`](PublicVerification/Axioms.lean)
  prints 76 axiom reports. [`scripts/check_public_axioms.py`](scripts/check_public_axioms.py)
  checks that Theorem 1.1 uses exactly `propext`, `Classical.choice` and `Quot.sound`, and that
  the 24 registered results of other works and every other report use only these three.
- **Independent check of the statement.** The challenge in
  [`FiniteAvalanchesAudit/MainOrigin/`](FiniteAvalanchesAudit/MainOrigin/) imports mathlib alone
  and rebuilds Theorem 1.1 and the definitions it uses from captured kernel data.
  [leanprover/comparator](https://github.com/leanprover/comparator) checks the pair with the Lean
  kernel and the nanoda kernel, and permits exactly the three standard axioms.
- **Fixed statements.** [`audit/current-statements.json`](audit/current-statements.json) records,
  for each numbered statement, the line range and SHA-256 of its source in the paper and the hash
  of its Lean declaration. [`audit/source-inventory.json`](audit/source-inventory.json) records the
  hash of every source file of the library.
- **Continuous integration.** The **CI** workflow builds every module with warnings treated as
  errors and checks the axiom reports and the list of results of other works. The **Comparator audit**
  workflow runs the comparator on the pair. Both run on every push to `main`.

[`docs/verification.md`](docs/verification.md) describes the checks in more detail. The library has
about 253,600 lines of Lean in 1,554 files, built on mathlib and Lattice-Probability.

## Building

Install [elan](https://github.com/leanprover/elan); the toolchain is named in
[`lean-toolchain`](lean-toolchain). From a fresh clone:

```bash
lake exe cache get        # prebuilt mathlib
bash scripts/ci_build.sh  # the build and the axiom checks run by the continuous integration
```

`scripts/ci_build.sh` checks the list of results of other works
(`scripts/check_public_inputs.py`), builds every module with warnings as errors, prints the 76
axiom reports of `PublicVerification/Axioms.lean`, and checks them
(`scripts/check_public_axioms.py`). `lake build` alone builds the library. Further notes are in
[`CONTRIBUTING.md`](CONTRIBUTING.md).

The toolchain is Lean `v4.35.0-rc2`, with mathlib at `065356127b1dc0016f66b7283ce0ce2c4055aa55` and
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at
`4813e841be22ce80bb1ad2d24ba606a63eb98b8a`, recorded in [`lake-manifest.json`](lake-manifest.json).

## Running the comparator

The comparator tools are fixed at the revisions in
[`audit/comparator-tool-pins.json`](audit/comparator-tool-pins.json). On Linux, from a fresh
clone:

```bash
bash scripts/build_comparator_tools.sh <tools-dir>
COMPARATOR_TOOLS=<tools-dir> bash scripts/run_comparators.sh
```

The first command builds `leanprover/comparator`, `lean4export`, nanoda and landrun at those
revisions; the second checks the pair and expects `Your solution is okay!`. The workflow
[`comparator.yml`](.github/workflows/comparator.yml) runs the same steps.

## Repository layout

```text
FiniteAvalanches/              the development: sandpiles and waves (Sandpile/), spanning trees
                               and Wilson's algorithm (Trees/, Wilson/), probability (Probability/,
                               MeasureTheory/), electrical networks and plane drawings
                               (Electrical/), the needle and revealed-roots estimates (Needle/,
                               RevealedRoots/), the paper's statements (Paper/, Statements/) and
                               the results of other works (External/)
FiniteAvalanchesCurrent/       the numbered statements of the paper, with Theorem 1.1 in
                               RegisteredPast/Main.lean
FiniteAvalanchesFrozen/, FiniteAvalanchesProofs/
                               Lemma 6.1 and its proof
CurrentSource/, CurrentRegisteredPast/, CurrentMain/, CurrentMean/, CurrentRootConsumers/,
Checks/ and the top-level modules
                               the electrical construction on the actual networks and the
                               assembly of Theorem 1.1
FiniteAvalanchesAudit/         the comparator challenge, solution and configuration
PublicVerification/Axioms.lean the axiom reports
audit/                         the list of results of other works, the statement map, the source
                               inventory and the comparator tool pins
docs/                          verification.md and electrical-voltage.md
scripts/                       the build, axiom, input and comparator checks
```

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the
direction of Ahmed Bou-Rabee. The mathematics of the paper was developed with OpenAI models, as the
paper's statement on the use of artificial intelligence describes. Every proof is checked by the
Lean kernel. The models and tooling are disclosed in [`formalization.yaml`](formalization.yaml),
following the [mathlib-initiative](https://github.com/mathlib-initiative/formalization.yaml)
standard.

## Copied code

Some modules are copied from other repositories, with attribution and never through a Lake
dependency. Each copied file starts with a header naming its source repository, module path and
commit and the changes made; [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) lists them.

| Source | Commit | Files in this repository |
| --- | --- | --- |
| Álvaro Begué, [schoenflies-lean](https://github.com/alonamaloh/schoenflies-lean) (Apache License 2.0, text in [`FiniteAvalanches/Support/Schoenflies/LICENSE`](FiniteAvalanches/Support/Schoenflies/LICENSE)) | `05a43d29cde026618777db3d4e4316204ccca237` | the 128 modules under `FiniteAvalanches/Support/Schoenflies/` |
| Leonardo Bonanno, [lean-formalizations](https://github.com/leobon12/lean-formalizations) (no licence stated upstream) | `31e748330ee154d5f41537c4b01f71b8a5510c2d` | `FiniteAvalanches/Support/Plane/`: `Disconnect`, `PlanarCore`, `TopoDegree`, `TopoEilenberg`, `TopoJaniszewski`, `TopoSep` |
| [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) (Apache License 2.0) | `0b6994229ccf31047ae7b654ecbec59496594700` | `FiniteAvalanches/Support/Plane/`: `FinitePointComplement`, `LocalFaceIncidence`; `FiniteAvalanches/Wilson/`: `LoopErasureComposition`, `CyclePopping/Basic`, `CyclePopping/Erasure`, `CyclePopping/Trace` |
| [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) (Apache License 2.0) | `99cfc20cb60d38c947523641e991a84350e77309` | `FiniteAvalanches/Walk/`: `SiteTranslation`, `IidBlocks`, `EuclidNormCoord` (one lemma) |

## Authors and citation

The Lean development and the paper are by **Ahmed Bou-Rabee**. To cite the formalization, use
[`CITATION.cff`](CITATION.cff); please also cite the paper.

This formalization is built on [Lean 4](https://lean-lang.org),
[Mathlib](https://github.com/leanprover-community/mathlib4) and
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability); the comparator
audit uses [`leanprover/comparator`](https://github.com/leanprover/comparator). Third-party
notices are in [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md).

## License

The Lean code is licensed under the Apache License 2.0; see [`LICENSE`](LICENSE). The paper
source is not included in this repository.
