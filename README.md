# The entropy budget of a quantum machine: a sharp heat and purification frontier

A Lean development for finite-dimensional Markovian quantum dynamics with detailed-balance jump pairs. The main result is the dimension-independent upper frontier for reservoir entropy flux at a given rate of system entropy change when affinities have a common cap and the specified thermal jump family satisfies an operator-norm coupling budget. One physical qubit attains the normalized frontier at its literal single-jump scale. The development also treats finite-time trajectories, synchronized feedback histories, and actual efficient-measurement and subsystem-reset entropy charges.

## Build and verification

Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned. From an empty build tree, on a prepared host, use:

```sh
lake exe cache get
lake --wfail build
lake comparator --config comparator.json
```

Comparator requires a supported Bubblewrap sandbox. Do not disable it. The frozen proof and Challenge/configuration passed a protected local default-kernel comparison on 23 December 2026, followed by `lake comparator --config comparator.json --paranoid` in the same protected environment. All six bundled checkers (Lean default and paranoid, lean4lean, nanoda, con-leche, con-ron) accepted the solution. The clean build completed 18,252 jobs; all 139 named axiom diagnostics used only `propext`, `Classical.choice`, and `Quot.sound`. The 27 Challenge holes are intentional statement obligations; the proved Solution contains none. All proof and configuration hashes matched before and after. This is local protected preflight, not Palomar's own verification or registration, and not a novelty or human-review certificate.

The exact target names are listed in `comparator.json`; the statement types are in the Mathlib-only `Challenge.lean` and proofs in `Solution.lean`. `check_statement_text.py` checks literal statement/definition text identity, not kernel comparison. `replay.sh` is a secondary strict direct source replay using already built pinned dependency paths.

## Exact scope

- `HeatCeiling.physical_thermal_chain`: arbitrary finite-dimensional positive Hermitian trace-one state, literal thermal paired jumps, unital neutral dissipators and actual operator budget. The finite-affinity heat/entropy frontier and supporting inequality use the literal spectral von Neumann entropy derivative. Path assumptions include open-neighborhood differentiability, common positive spectral enclosure, bounded velocity and literal generator equality.
- `HeatCeiling.physical_integrated_frontier_time_neutral`: finite-time accumulated heat bounded by the same frontier at net actual entropy change; fixed thermal family and budget, arbitrary time-varying unital jump family and Hamiltonian, positive time and budget; explicit integrability and above path assumptions.
- `HeatCeiling.physical_mean_heat_bound`: physical finite-time mean heat bounded by the zero-entropy flux ceiling plus an explicit dimension/time correction.
- `HeatCeiling.qubit_actual_frontier`: literal positive diagonal qubit state, exact relaxation, actual heat and entropy derivatives; one fixed single-jump scale `Γ = 1+exp(-s)`.
- `HeatCeiling.actual_feedback_cycle`: exact complete diagonal Kraus measurement and conditional flip, with weighted branches resetting to original state for all sufficiently short positive waits.
- `HeatCeiling.actual_feedback_heat_entropy_rates`: right limits of literal integrated heat and actual entropy-difference rates.
- `HeatCeiling.finite_feedback_frontier`: weighted assembly from branchwise integrated support/floor inequalities and an explicit entropy accounting equality. This is not a derivation of an arbitrary quantum measurement ledger.

- `HeatCeiling.repeated_cycle_limit`: actual finite binary histories with literal branch-scaled qubit Lindblad derivative, Kraus/flip outcomes and integrated heat; normalized heat/removal rates converge uniformly with arbitrary positive integer cycle count, including n(t) varying with short wait t. Does not assert a physical register bit accounting law or fixed wall-clock thermodynamic overhead.
- `HeatCeiling.physical_second_law`, `physical_integrated_second_law`: actual heat plus total entropy rate is nonnegative in instantaneous and integrated full-rank paths.
- `HeatCeiling.adaptive_physical_heat_frontier`: literal conditioned paths through finitely many synchronized rounds, common bath and actual state energy budget, derived entropy ledger from the supplied probability flow and conditional entropy data; both physical lower and upper inequalities. The theorem requires normalized rows of T and nonnegative level weights; interpretation as stochastic transitions and valid physical terminal states requires the caller's physical data. This particular integrated endpoint does not derive the cumulative Shannon/reset charge; separate actual one-operation charge endpoints now appear below.
- `HeatCeiling.lambert_root_exists`, `kappa_limit`, `physical_purification_ceiling`, `physical_purification_attained`: unique positive root of log(v)=-1-v, scalar purification rate converging to it, actual thermal matrix entropy-rate lower bound at finite Y and literal one-qubit attainment at its fixed jump scale. No extrapolation to arbitrary scale or singular-state path regularity.

Further finite quantum entropy targets:
- PSD diagonal entropy bound, nonnegative entropy, and both classical/quantum log-card dimension bounds, including singular states.
- Rectangular isometry entropy invariance, with zero-padded spectral multiplicities.
- Literal efficient measurement with one arbitrary Kraus matrix per finite outcome and exact completeness: S(input) <= H(p)+Σp S(normalized output). Literal outcome trace masses sum to input trace, and positive-mass outputs are PSD trace one. Zero-mass outcomes use a zero normalized matrix convention and contribute zero. A normalized input is required to interpret p as a probability distribution.
- Actual bipartite quantum entropy subadditivity for arbitrary PSD trace-one states, and literal reset of one subsystem to a pure basis state preserving the other partial trace: entropy drop at most log subsystem dimension. Includes mixed, entangled and singular states.

The weighted operation endpoints `physical_operation_charge` and `adaptive_physical_operation_charges` apply actual efficient Kraus or pure-subsystem reset charges at synchronized record boundaries. The expected post-operation entropy in the supplied record kernel is bound to the literal physical formula, and the total charge is the weighted sum of Shannon entropy or log reset dimension. No arbitrary instrument-tree construction or a single monolithic charged-frontier theorem is claimed. Entropy is measured in nats.

## Limitations and prior work

The thermal trajectory theorem assumes positive full-rank paths with the stated regularity, common spectral enclosure, velocity and integrability conditions. The finite quantum entropy inequalities include singular states, but this does not establish singular continuous-time dynamics. Arbitrary asynchronous instrument histories, jump-scale and multibath attainment beyond the literal qubit witness, strong-drive steady attainment, and the sealed quantum memory/coherent-information results are outside the selected formal targets. The latter are treated separately in writing. The proof formalizes an entropy frontier under the physically specified bath-jump representation, not a representation-independent universal thermodynamic limit.

Menczel, Flindt and Brandner (2020) provide the spectral jump-pair aggregation underlying the common-affinity case. The specific heterogeneous-cap extremal step and its feedback interpretation are the candidate mathematical contribution; priority is not asserted. The standard finite quantum entropy charge inequalities are supporting facts, not presented as novel in isolation. See the accompanying manuscript for wider attribution, including Shiraishi–Saito–Tasaki and Tajima–Funo.

## Contributions

The development was AI-assisted. OpenAI ChatGPT/Codex agents contributed mathematical exploration and proof drafting, Lean formalization, independent proof criticism, source replay and package engineering. An independent protected and paranoid preflight was reported by the contributor from a Claude-assisted workflow. Exact underlying model/version identifiers for all involved systems are unavailable. Machine checking and AI review do not constitute human review. John Tripodo is the sole human contributor. The work is primarily AI-generated; he reports that none of the contribution was personally checked and understood. The standalone Lean source is licensed under Apache-2.0. The accompanying manuscript is licensed separately under CC BY 4.0.
