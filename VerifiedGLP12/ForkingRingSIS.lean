/-
GLP12 (Güneysu, Lyubashevsky, Pöppelmann, CHES 2012), forking extraction.

Two accepting transcripts that share a commitment (or a rounded commitment
plus a hint residual) differ by a short vector in the kernel of the row
`[a | 1 | t]`. A distinct challenge makes that Ring-SIS solution nonzero,
and the ℓ∞ size is twice the individual response bounds.
-/

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VerifiedGLP12

variable {R : Type*} [CommRing R]

/-- Triangle inequality for an integer difference. -/
theorem glp_int_abs_sub_le (x y : ℤ) : |x - y| ≤ |x| + |y| := by
  have hnat : (x + -y).natAbs ≤ x.natAbs + (-y).natAbs := Int.natAbs_add_le x (-y)
  rw [← sub_eq_add_neg, Int.natAbs_neg] at hnat
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast hnat

/-- Shared uncompressed commitment yields a Ring-SIS relation. -/
theorem glp_forking_sis_relation
    (a t z1 z2 c z1' z2' c' : R)
    (h : a * z1 + z2 - t * c = a * z1' + z2' - t * c') :
    a * (z1 - z1') + (z2 - z2') - t * (c - c') = 0 := by
  have hdiff :
      a * z1 + z2 - t * c - (a * z1' + z2' - t * c') = 0 := by
    rw [h]
    ring
  have hrew :
      a * (z1 - z1') + (z2 - z2') - t * (c - c') =
        a * z1 + z2 - t * c - (a * z1' + z2' - t * c') := by
    ring
  rw [hrew, hdiff]

/-- Rounded checks `a * z - t * c = u` plus residuals with `u + r = u' + r'`
still produce an approximate SIS relation. The residual absorbs the
rounding and carry hint that the compressed verifier drops. -/
theorem glp_forking_compressed_approx_sis
    (a t z1 c z1' c' u1 u1' r1 r1' : R)
    (hu : a * z1 - t * c = u1)
    (hu' : a * z1' - t * c' = u1')
    (hrec : u1 + r1 = u1' + r1') :
    a * (z1 - z1') + (r1 - r1') - t * (c - c') = 0 := by
  have hL : a * z1 - t * c + r1 = u1 + r1 := by
    rw [hu]
  have hR : u1' + r1' = a * z1' - t * c' + r1' := by
    rw [hu']
  have hsame : a * z1 - t * c + r1 = a * z1' - t * c' + r1' := by
    rw [hL, hrec, hR]
  have hdiff :
      a * z1 - t * c + r1 - (a * z1' - t * c' + r1') = 0 := by
    rw [hsame]
    ring
  have hrew :
      a * (z1 - z1') + (r1 - r1') - t * (c - c') =
        a * z1 - t * c + r1 - (a * z1' - t * c' + r1') := by
    ring
  rw [hrew, hdiff]

/-- A forked challenge is immediately a nonzero kernel triple
`(Δz1, Δz2, Δc)` for the row `[a | 1 | t]`. The signed SIS solution
`(Δz1, Δz2, -Δc)` is the same triple with the challenge coordinate flipped. -/
theorem glp_forking_nontriviality
    (z1 z2 c z1' z2' c' : R) (hc : c ≠ c') :
    (z1 - z1', z2 - z2', c - c') ≠ ((0, 0, 0) : R × R × R) := by
  intro heq
  injection heq with _ hrest
  injection hrest with _ hsub
  exact hc (sub_eq_zero.mp hsub)

/-- Extracted differences stay inside twice the transcript ℓ∞ bounds:
`|Δz1| ≤ 2 (k - ω)`, `|Δr1| ≤ 2 (α + (k - ω))`, and `|Δc| ≤ 2`. -/
theorem glp_extracted_sis_linf_bounds
    (k ω α z1 z1' r1 r1' c c' : ℤ)
    (hz1 : |z1| ≤ k - ω) (hz1' : |z1'| ≤ k - ω)
    (hr1 : |r1| ≤ α + (k - ω)) (hr1' : |r1'| ≤ α + (k - ω))
    (hc : |c| ≤ 1) (hc' : |c'| ≤ 1) :
    |z1 - z1'| ≤ 2 * (k - ω) ∧
      |r1 - r1'| ≤ 2 * (α + (k - ω)) ∧
      |c - c'| ≤ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have htri := glp_int_abs_sub_le z1 z1'
    linarith
  · have htri := glp_int_abs_sub_le r1 r1'
    linarith
  · have htri := glp_int_abs_sub_le c c'
    linarith

end VerifiedGLP12
