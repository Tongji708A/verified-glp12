/-
GLP12 (Güneysu, Lyubashevsky, Pöppelmann, CHES 2012) uniform `ℓ_∞` rejection.

Masks are drawn from the box `y ∈ [-k, k]`. A response `z = y + s * c` is kept
only when `|z| ≤ k - ω`. Every accepted integer then has exactly one preimage
inside the box, so the output law does not depend on the secret.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VerifiedGLP12

open Finset BigOperators

/-- Triangle inequality on `ℤ`, from the lattice absolute value. -/
theorem int_abs_add_le (a b : ℤ) : |a + b| ≤ |a| + |b| := by
  rw [abs_le']
  constructor
  · linarith [le_abs_self a, le_abs_self b]
  · linarith [neg_le_abs a, neg_le_abs b]

/-- A finset sum is at most the sum of absolute values. -/
theorem int_abs_sum_le_sum_abs {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (int_abs_add_le (f a) (∑ i ∈ s, f i)) (add_le_add_right ih _)

/-- Each ternary product has absolute value at most one. -/
theorem ternary_product_abs_le_one (a b : ℤ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * b| ≤ 1 := by
  rcases Int.abs_le_one_iff.mp ha with rfl | rfl | rfl <;>
    rcases Int.abs_le_one_iff.mp hb with rfl | rfl | rfl <;>
    decide

/-- Summing the constant `1` recovers the cardinality. -/
theorem int_sum_one_eq_card {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    ∑ _i ∈ s, (1 : ℤ) = (s.card : ℤ) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ih]
    push_cast
    ring

/-- Sparse ternary inner product is at most the Hamming weight of `c`. -/
theorem ternary_sparse_inner_bound {n : ℕ} (s c : Fin n → ℤ) (S : Finset (Fin n))
    (hs : ∀ j : Fin n, |s j| ≤ 1) (hc : ∀ j : Fin n, |c j| ≤ 1)
    (hsupp : ∀ j, j ∉ S → c j = 0) :
    |∑ j ∈ S, s j * c j| ≤ (S.card : ℤ) ∧
      ∑ j : Fin n, s j * c j = ∑ j ∈ S, s j * c j := by
  have hterm : ∀ j ∈ S, |s j * c j| ≤ 1 := fun j _ =>
    ternary_product_abs_le_one (s j) (c j) (hs j) (hc j)
  have hbound : |∑ j ∈ S, s j * c j| ≤ (S.card : ℤ) := by
    calc
      |∑ j ∈ S, s j * c j| ≤ ∑ j ∈ S, |s j * c j| := int_abs_sum_le_sum_abs S _
      _ ≤ ∑ j ∈ S, (1 : ℤ) := Finset.sum_le_sum hterm
      _ = (S.card : ℤ) := int_sum_one_eq_card S
  have hsupport : ∑ j : Fin n, s j * c j = ∑ j ∈ S, s j * c j :=
    (Finset.sum_subset (subset_univ S) (fun j _ hj => by
      rw [hsupp j hj, mul_zero])).symm
  exact ⟨hbound, hsupport⟩

/-- Accepted `z` has its mask `y = z - sc` inside `[-k, k]`. -/
theorem box_rejection_preimage_in_mask_range (k ω sc z : ℤ)
    (hsc : |sc| ≤ ω) (hz : |z| ≤ k - ω) :
    -k ≤ z - sc ∧ z - sc ≤ k := by
  rw [abs_le'] at hsc hz
  constructor <;> linarith

/-- Widths of the acceptance window and of the sampling box. -/
theorem acceptance_box_cardinality (k ω : ℤ) (hk : 0 ≤ k) (hω : ω ≤ k) :
    0 ≤ k - ω ∧
      (Finset.Icc (-(k - ω)) (k - ω)).card = (2 * (k - ω) + 1).toNat ∧
      (Finset.Icc (-k) k).card = (2 * k + 1).toNat := by
  refine ⟨?_, ?_, ?_⟩
  · exact And.left ⟨by linarith [hω], hk⟩
  · rw [Int.card_Icc]
    exact congrArg Int.toNat (by ring)
  · rw [Int.card_Icc]
    exact congrArg Int.toNat (by ring)

/-- One step past `k - ω` pushes the mask for `sc = -16` out of `[-k, k]`. -/
theorem loose_rejection_boundary_leaks_secret :
    let k : ℤ := 32768
    let ω : ℤ := 16
    let scPos : ℤ := 16
    let sc : ℤ := -16
    let z : ℤ := k - ω + 1
    let y : ℤ := z - sc
    scPos = ω ∧ z = 32753 ∧ y = 32769 ∧ k < y ∧ ¬ (-k ≤ y ∧ y ≤ k) := by
  decide

end VerifiedGLP12
