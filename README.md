# Verified GLP12 in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-glp12/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-glp12/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Practical Lattice-Based Cryptography: A Signature Scheme for Embedded Systems* (the **GLP12** signature scheme) by Tim Güneysu, Vadim Lyubashevsky, and Thomas Pöppelmann (CHES 2012, LNCS 7428, pp. 530–547 / [IACR ePrint 2012/335](https://eprint.iacr.org/2012/335)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the Ring-LWE verification algebra, uniform box rejection-sampling plateau, `2α + 1` carry-hint signature compression, and 2-forking Ring-SIS security reduction of **GLP12** (23 machine-checked declarations across 4 modules, kernel trust level 0):

- **Ring-LWE Key & Verification Identities (`RingLWEKeyEquation.lean`)**: Exact linear cancellation `a z_1 + z_2 - t c = a y_1 + y_2` over arbitrary commutative rings and module matrices, plus concrete verification of GLP12 Set-I embedded parameters (`q = 8383489`, `1024 ∣ q - 1` for `n = 512` negacyclic NTT, `k = 32768`, `ω = 16`).
- **Uniform `ℓ_∞` Box Rejection Sampling (`UniformBoxRejection.lean`)**: Sparse ternary challenge inner-product bound `|⟨s, c⟩| ≤ ω`, exact preimage containment `y = z - s c ∈ [-k, k]` for every accepted `z ∈ [-(k - ω), k - ω]`, exact discrete interval cardinalities `2(k - ω) + 1` vs. `2k + 1`, and an off-by-one boundary key-leakage witness.
- **`2α + 1` Signature Compression & Ternary Carry Hints (`GLPCompressionCarry.lean`)**: Centered odd-modulus Euclidean decomposition around `2α + 1`, zero-hint stability whenever `|glpLow u α - z_2| ≤ α`, exact high-bits recovery, and the sharp ternary carry bound `glpHint ∈ {-1, 0, 1}` when `|z_2| ≤ α`.
- **2-Forking Ring-SIS Extraction (`ForkingRingSIS.lean`)**: Exact uncompressed and compressed (`r_1, r_1'` rounding-residual) 2-forking Ring-SIS kernel equations `[a | 1 | -t] · (Δz_1, Δr, Δc) = 0`, non-triviality for distinct challenges `c ≠ c'`, and `ℓ_∞` extracted witness bounds.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Ring-LWE key/verification cancellation & GLP12 Set-I (`q = 8383489, n = 512`) parameter invariants | `glp_verification_identity`, `glp_scalar_multiset_sum`, `glp_scalar_sum`, `glp_module_verification_identity`, `glp_set1_params_valid` | [`RingLWEKeyEquation.lean`](VerifiedGLP12/RingLWEKeyEquation.lean) |
| Ternary sparse inner-product bound, uniform box preimage invariance, and off-by-one boundary leak | `int_abs_add_le`, `int_abs_sum_le_sum_abs`, `ternary_product_abs_le_one`, `int_sum_one_eq_card`, `ternary_sparse_inner_bound`, `box_rejection_preimage_in_mask_range`, `acceptance_box_cardinality`, `loose_rejection_boundary_leaks_secret` | [`UniformBoxRejection.lean`](VerifiedGLP12/UniformBoxRejection.lean) |
| Odd-window `2α + 1` centered rounding, zero-carry margin, and ternary `{-1, 0, 1}` hint recovery | `glp_window_pos`, `glp_decomp_exact`, `glp_low_centered_bounds`, `glp_no_carry_when_low_margin`, `glp_hint_exact_recovery` | [`GLPCompressionCarry.lean`](VerifiedGLP12/GLPCompressionCarry.lean) |
| Uncompressed & compressed 2-forking Ring-SIS reductions and extracted `ℓ_∞` norm bounds | `glp_int_abs_sub_le`, `glp_forking_sis_relation`, `glp_forking_compressed_approx_sis`, `glp_forking_nontriviality`, `glp_extracted_sis_linf_bounds` | [`ForkingRingSIS.lean`](VerifiedGLP12/ForkingRingSIS.lean) |

Total machine-checked declarations audited: **23** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization of GLP12, two boundary-level verification problems in rejection sampling and signature compression surfaced and were solved:

1. **Off-by-One `< k - ω` vs. `≤ k - ω` Rejection Boundary & Secret Leakage ([`UniformBoxRejection.lean`](VerifiedGLP12/UniformBoxRejection.lean))**:
   - **Open Problem During Verification**: Secondary descriptions of lattice box rejection frequently mix `< k - ω` and `≤ k - ω`, whereas loosening the acceptance threshold by even `+1` (`z = k - ω + 1 = 32753` under GLP12 Set-I parameters `k = 32768, ω = 16`) destroys the mask preimage for `s c = -16` (`32769 > 32768`) and leaks secret sign information (`loose_rejection_boundary_leaks_secret`).
   - **Our Solution**: We prove that the exact inclusive boundary `|z| ≤ k - ω` with `|s c| ≤ ω` guarantees `-k ≤ z - s c ≤ k` (`box_rejection_preimage_in_mask_range`) with secret-independent acceptance cardinality `2(k - ω) + 1` (`acceptance_box_cardinality`), establishing zero-leakage uniformity at the tightest safe boundary.
2. **Odd-Window `2α + 1` Remainder Symmetry vs. Power-of-Two Tie-Breaking ([`GLPCompressionCarry.lean`](VerifiedGLP12/GLPCompressionCarry.lean))**:
   - **Open Problem During Verification**: Standard Euclidean modulo produces non-negative remainders `[0, 2α + 1)` rather than the centered representative needed by GLP12's `z_2`-omission hint algorithm.
   - **Our Solution**: We define `glpLow x α := (x + α) % (2α + 1) - α` and prove exact closed-interval symmetry `[-α, α]` (`glp_low_centered_bounds`), zero-carry stability inside the low-bit margin (`glp_no_carry_when_low_margin`), and exact `z_1` recovery via ternary carry hints in `{-1, 0, 1}` (`glp_hint_exact_recovery`).

## Scope

This repository mechanizes the Ring-LWE verification identity, discrete uniform box rejection-sampling preimage bijection, odd-window `2α + 1` signature compression, and 2-forking Ring-SIS extraction algebra of GLP12. Hardware FPGA/AVR cycle counts, PRNG pseudorandomness, and ROM general forking-lemma probability bounds remain external to this formalization.

## Axiom Audit

[`VerifiedGLP12/Audit/Axioms.lean`](VerifiedGLP12/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedGLP12/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_glp12,
  author       = {Xu, Hao},
  title        = {{Verified GLP12}: A {Lean~4} Formalization of Uniform Box Rejection Sampling, Carry-Hint Compression, and {Ring-SIS} Extraction for {GLP12}},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-glp12}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Practical Lattice-Based Cryptography: A Signature Scheme for Embedded Systems* by Tim Güneysu, Vadim Lyubashevsky, and Thomas Pöppelmann (CHES 2012, LNCS 7428, pp. 530–547 / [IACR ePrint 2012/335](https://eprint.iacr.org/2012/335)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
