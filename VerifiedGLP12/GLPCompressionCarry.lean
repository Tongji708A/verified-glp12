/-
GLP12 (Güneysu, Lyubashevsky, Pöppelmann, CHES 2012), Section 3.

`Compress` / `Round` drops the low signature polynomial `z2` and keeps a sparse
carry hint. An integer `x` splits on the odd window `M = 2 * α + 1` by centered
rounding: the high digit is `(x + α) / M` and the low digit is `(x + α) % M - α`.
-/

import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VerifiedGLP12

/-- High digit of the centered base-`M` decomposition, `M = 2 * α + 1`. -/
def glpHigh (x α : ℤ) : ℤ := (x + α) / (2 * α + 1)

/-- Low digit, recentered into an interval of radius `α`. -/
def glpLow (x α : ℤ) : ℤ := (x + α) % (2 * α + 1) - α

/-- Carry hint: how many windows the low part `z2` shifts the high digit. -/
def glpHint (u z2 α : ℤ) : ℤ := glpHigh u α - glpHigh (u - z2) α

/-- Window length is positive whenever the radius is nonnegative. -/
theorem glp_window_pos (α : ℤ) (hα : 0 ≤ α) : 0 < 2 * α + 1 := by omega

/-- Exact reconstruction: high and low digits reassemble `x`. -/
theorem glp_decomp_exact (x α : ℤ) (hα : 0 ≤ α) :
    (2 * α + 1) * glpHigh x α + glpLow x α = x := by
  unfold glpHigh glpLow
  have hM : 0 < 2 * α + 1 := glp_window_pos α hα
  have hsplit := Int.mul_ediv_add_emod (x + α) (2 * α + 1)
  linarith

/-- The low digit lies in `[-α, α]`. -/
theorem glp_low_centered_bounds (x α : ℤ) (hα : 0 ≤ α) :
    -α ≤ glpLow x α ∧ glpLow x α ≤ α := by
  unfold glpLow
  have hM : 0 < 2 * α + 1 := glp_window_pos α hα
  have hr0 : 0 ≤ (x + α) % (2 * α + 1) := Int.emod_nonneg (x + α) hM.ne'
  have hrlt : (x + α) % (2 * α + 1) < 2 * α + 1 := Int.emod_lt_of_pos (x + α) hM
  constructor <;> omega

/-- If the centered low digit already absorbs `z2`, the high digit does not move.

`u - z2 = M * glpHigh u α + (glpLow u α - z2)` puts the adjusted numerator in
`[0, M)`, so Euclidean division returns the same quotient. Almost every GLP12
coordinate then needs an empty carry hint once `|z2|` is much smaller than `α`. -/
theorem glp_no_carry_when_low_margin (u z2 α : ℤ) (hα : 0 ≤ α)
    (hmargin : |glpLow u α - z2| ≤ α) :
    glpHigh (u - z2) α = glpHigh u α := by
  set M : ℤ := 2 * α + 1
  have hM : 0 < M := by simpa [M] using glp_window_pos α hα
  have habs : glpLow u α - z2 ≤ α ∧ -(glpLow u α - z2) ≤ α := abs_le'.mp hmargin
  set r : ℤ := glpLow u α - z2 + α
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hrlt : r < M := by dsimp [r, M]; linarith
  have hnum : (u - z2) + α = r + glpHigh u α * M := by
    have hdecomp : M * glpHigh u α + glpLow u α = u := by
      simpa [M] using glp_decomp_exact u α hα
    dsimp [r]
    linarith
  have hdiv : ((u - z2) + α) / M = r / M + glpHigh u α := by
    rw [hnum]
    exact Int.add_mul_ediv_right r (glpHigh u α) hM.ne'
  have hrdiv : r / M = 0 := Int.ediv_eq_zero_of_lt hr0 hrlt
  calc
    glpHigh (u - z2) α = ((u - z2) + α) / M := by simp [glpHigh, M]
    _ = r / M + glpHigh u α := hdiv
    _ = glpHigh u α := by rw [hrdiv, zero_add]

/-- A shift of size at most `α` moves the high digit by at most one window. -/
theorem glp_hint_exact_recovery (u z2 α : ℤ) (hα : 0 ≤ α) (hz : |z2| ≤ α) :
    glpHigh (u - z2) α + glpHint u z2 α = glpHigh u α ∧
      glpHint u z2 α ∈ ({-1, 0, 1} : Set ℤ) ∧
      -1 ≤ glpHint u z2 α ∧ glpHint u z2 α ≤ 1 := by
  have hrec : glpHigh (u - z2) α + glpHint u z2 α = glpHigh u α := by
    unfold glpHint
    ring
  set M : ℤ := 2 * α + 1
  have hM : 0 < M := by simpa [M] using glp_window_pos α hα
  have habs : z2 ≤ α ∧ -z2 ≤ α := abs_le'.mp hz
  set ru : ℤ := (u + α) % M
  set rv : ℤ := (u - z2 + α) % M
  have hru0 : 0 ≤ ru := Int.emod_nonneg (u + α) hM.ne'
  have hrv0 : 0 ≤ rv := Int.emod_nonneg (u - z2 + α) hM.ne'
  have hrult : ru < M := Int.emod_lt_of_pos (u + α) hM
  have hrvlt : rv < M := Int.emod_lt_of_pos (u - z2 + α) hM
  have hspan : -(M - 1) ≤ ru - rv ∧ ru - rv ≤ M - 1 := by constructor <;> omega
  have hsplit : z2 = M * glpHint u z2 α + (ru - rv) := by
    have hu : M * ((u + α) / M) + ru = u + α := by
      simpa [ru] using Int.mul_ediv_add_emod (u + α) M
    have hv : M * ((u - z2 + α) / M) + rv = u - z2 + α := by
      simpa [rv] using Int.mul_ediv_add_emod (u - z2 + α) M
    unfold glpHint glpHigh
    dsimp [M] at hu hv ⊢
    linarith
  have hside :
      glpHint u z2 α ≤ -2 ∨ 2 ≤ glpHint u z2 α ∨
        -1 ≤ glpHint u z2 α ∧ glpHint u z2 α ≤ 1 := by omega
  have hbnd : -1 ≤ glpHint u z2 α ∧ glpHint u z2 α ≤ 1 := by
    rcases hside with hle | hge | hok
    · have hmul : M * glpHint u z2 α ≤ M * (-2) :=
        Int.mul_le_mul_of_nonneg_left hle hM.le
      have : z2 ≤ -M - 1 := by linarith [hsplit, hspan.2, hmul]
      dsimp [M] at this
      linarith
    · have hmul : M * 2 ≤ M * glpHint u z2 α :=
        Int.mul_le_mul_of_nonneg_left hge hM.le
      have : M + 1 ≤ z2 := by linarith [hsplit, hspan.1, hmul]
      dsimp [M] at this
      linarith
    · exact hok
  have htri : glpHint u z2 α = -1 ∨ glpHint u z2 α = 0 ∨ glpHint u z2 α = 1 := by
    omega
  have hmem : glpHint u z2 α ∈ ({-1, 0, 1} : Set ℤ) := by
    rcases htri with h | h | h <;> simp [h]
  exact ⟨hrec, hmem, hbnd⟩

end VerifiedGLP12
