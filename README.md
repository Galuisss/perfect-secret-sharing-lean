# Perfect secret sharing at the almost-entropic optimum

[![Lean verification](https://github.com/Galuisss/perfect-secret-sharing-lean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/Galuisss/perfect-secret-sharing-lean/actions/workflows/lean.yml)

This repository verifies the main theorems of Xuyang Peng’s *Perfect secret sharing at the almost-entropic optimum* in Lean 4. It covers arbitrary finite access structures, the minimum number of participants for a separation from linear schemes, and the nine-participant duality gap.

The secret is indexed by `none`, participant coordinates by `some i`. The internal entropy API uses nats. [Units](Sharing/Units.lean) gives the bit statements and [Erasure](Sharing/Erasure.lean) proves that the profile cone equals the closure of ordinary finite-law entropy vectors in bits.

## Verification

Run these commands in the directory containing this file with Lean 4.35.0 and Python 3. The first command fetches the upstream finite entropy sources. All application certificates are included as Lean data.

```sh
python3 prepare.py
lake exe cache get
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean
./replay.sh
```

`Audit.lean` prints the transitive axioms of the main theorems. `replay.sh` rechecks the project and upstream finite entropy declarations against Mathlib with the Lean kernel. It rejects axioms other than `propext`, `Classical.choice` and `Quot.sound`.

## Theorems

| Paper | Declaration | Proof |
|---|---|---|
| 1.1 | `Sharing.realization_bits`, `Sharing.perfect_region` | [Quasi-uniform approximation](Sharing/Flat.lean), [finite construction](Sharing/Realize/Block.lean), [limits](Sharing/Realize/Rate.lean), [closure](Sharing/Closure.lean) |
| 1.2 | `Sharing.optimal_cost` | [Attainment](Sharing/Optimum.lean), [support costs](Sharing/Rate.lean), [relative defects and liminf](Sharing/Sequence.lean) |
| 2.1 | `Sharing.exact_coloring_bits` | [Moments](Sharing/Color/Moment.lean), [correction](Sharing/Color/Finite.lean), [parameters](Sharing/Parameters.lean), [rationalization](Sharing/Rational.lean), [joint laws](Sharing/Bridge.lean) |
| 2.2 | `Sharing.projection_bounds` | [Expansion](Sharing/RowExpansion.lean), [weighted row bounds](Sharing/RowBounds.lean) |
| 5.1 | `Sharing.partial_to_perfect`, `Sharing.optimal_gap` | [Principal extensions](Sharing/Gap.lean), [gap optimization](Sharing/GapFormula.lean) |
| 5.2 | `Sharing.optimal_certificate` | [Separation](Sharing/Separation.lean), [marginal weights](Sharing/Certificate.lean) |
| 5.3 | `Sharing.Five.five_participants` | [At most four players](Sharing/Small.lean), [binary upper bound](Sharing/Five/Binary.lean), [lower bounds](Sharing/Five/Lower.lean), [ten components](Sharing/Five/Gamma30.lean), [all fifteen strict inclusions](Sharing/Five.lean) |
| 6.1 | `Sharing.Nine.nine_participants` | [Bases and duality](Sharing/Nine/Bases.lean), [finite fields](Sharing/Nine/PrimalData.lean), [entropy transfer](Sharing/Nine/PrimalEntropy.lean), [nonattainment](Sharing/Nine/Nonattainment.lean), [weighted inequality](Sharing/Nine/Dual.lean) |

The subspace representation of linear schemes is in [LinearSpec](Sharing/LinearSpec.lean). [LinearEntropy](Sharing/LinearEntropy.lean) derives the entropy profile by restricting a uniformly chosen linear functional. [Regions](Sharing/Regions.lean) takes the closure of the upward-closed budgets. The [AK extension](Sharing/AK.lean) is shared by the five- and nine-participant lower bounds.

## Proof choices

* The weighted projections are conjugated by the diagonal matrix of square roots of atom masses. The expansion induction proves a bound of the form `K b^m` for every `b > 1`. A fixed power, chosen after `b`, suffices. The binomial sum over exceptional tensor positions is then absorbed by this rate.
* A sequence of rational-linear maps from ℝ to ℚ converges pointwise to the identity and eventually fixes 1. Applying a single map to the final finite law preserves all rational marginal equations. This also preserves strict positivity for all sufficiently late maps.
* The four-player classification enumerates all 166 nontrivial monotone labeled structures. The 28 representatives come with matrices, reconstruction coefficients and privacy witnesses. Four classes have optimal maximum ratio 3/2. The others have ratio one.
* The rank-six representation uses characteristic two. Polynomial identities indexed by circuits give a bounded list of possible values of each missing coordinate away from exceptional inputs. The full tuple determines the six inputs. Nonattainment uses the Fano and non-Fano contractions on a common positive-support alphabet.

## Sources

* [Sarvesh Kapre’s Csirmaz formalization](https://github.com/sarveshkapre/discoveries/tree/cd1dabbb5110d5c01432aff04f0899aa4c658e0e/solves/csirmaz-duality/formal/src) supplies finite probability laws, entropy profiles, type class counting and principal extensions. `prepare.py` selects 28 modules at the linked revision, removes the independent spanning-matroid construction and adapts the proof syntax to Lean 4.35. For an offline copy use `python3 prepare.py /path/to/formal/src`.
* Shahram Khazaei, [*General versus Linear Secret Sharing under Statistical Security on Five Participants*](https://opencryptology.org/2026/1646), [verification material](https://doi.org/10.5281/zenodo.21871835), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [The five-player files](Sharing/Five/) adapt the group systems, probability tables, component weights and linear certificates into Lean data. They include explicit linear witnesses and decoders.
* The nine-player certificate in the appendix gives the 547 signed multiplicities. [CertificateRows](Sharing/Nine/CertificateRows.lean) interprets them, and [Certificate](Sharing/Nine/Certificate.lean) validates the sum.
