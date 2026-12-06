/-
GLP12 (Güneysu, Lyubashevsky, Pöppelmann, CHES 2012, LNCS 7428).

Ring-LWE public key `t = a * s1 + s2` and the uncompressed Schnorr-like
lattice check `a * z1 + z2 - t * c = a * y1 + y2`, together with the
matrix form on coefficient vectors and the Set-I embedded parameters
(`q = 8383489`, degree `512`, `k = 32768`, `ω = 16`).
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace VerifiedGLP12

open Finset BigOperators

variable {R : Type*} [CommRing R]

/-- GLP12 public key `t = a * s1 + s2`. -/
def glpPublicKey (a s1 s2 : R) : R :=
  a * s1 + s2

/-- Commitment `a * y1 + y2`. -/
def glpCommit (a y1 y2 : R) : R :=
  a * y1 + y2

/-- First response `z1 = y1 + s1 * c`. -/
def glpZ1 (y1 s1 c : R) : R :=
  y1 + s1 * c

/-- Second response `z2 = y2 + s2 * c`. -/
def glpZ2 (y2 s2 c : R) : R :=
  y2 + s2 * c

/-- Uncompressed verification rearranges to the commitment. -/
theorem glp_verification_identity (a y1 y2 s1 s2 c : R) :
    a * glpZ1 y1 s1 c + glpZ2 y2 s2 c - glpPublicKey a s1 s2 * c
      = glpCommit a y1 y2 := by
  simp only [glpZ1, glpZ2, glpPublicKey, glpCommit]
  ring

/-- Pull a scalar out of a multiset sum. -/
theorem glp_scalar_multiset_sum (c : R) (m : Multiset R) :
    c * m.sum = (m.map fun x => c * x).sum := by
  induction m using Multiset.induction with
  | empty => simp [Multiset.map_zero, Multiset.sum_zero, mul_zero]
  | cons a m ih => simp [Multiset.sum_cons, Multiset.map_cons, ih, mul_add]

/-- Pull a scalar out of a finset sum. -/
theorem glp_scalar_sum {ι : Type*} (s : Finset ι) (c : R) (f : ι → R) :
    c * ∑ i ∈ s, f i = ∑ i ∈ s, c * f i := by
  unfold Finset.sum
  rw [glp_scalar_multiset_sum]
  simp only [Multiset.map_map, Function.comp_apply]

/-- Coefficient form: `a_mat` acts on length-`n` vectors and `c` is a scalar. -/
theorem glp_module_verification_identity {n : ℕ}
    (a_mat : Fin n → Fin n → R) (s1 s2 y1 y2 : Fin n → R) (c : R) :
    ∀ i : Fin n,
      (∑ j, a_mat i j * (y1 j + c * s1 j)) + (y2 i + c * s2 i)
        - c * ((∑ j, a_mat i j * s1 j) + s2 i)
      = (∑ j, a_mat i j * y1 j) + y2 i := by
  intro i
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hscale (j : Fin n) : a_mat i j * (c * s1 j) = c * (a_mat i j * s1 j) := by
    ring
  simp_rw [hscale]
  rw [← glp_scalar_sum Finset.univ c fun j => a_mat i j * s1 j]
  ring

/- Set I. `q - 1 = 8383488` is divisible by `2 * 512 = 1024`, which is the
negacyclic NTT condition. `2^23 - 2^13 + 1` equals `8380417`, a different
integer. The signature window uses `k - ω = 32752 > 0`. -/

def glpModulus : ℕ := 8383489

def glpDegree : ℕ := 512

def glpBoundK : ℕ := 32768

def glpOmegaVal : ℕ := 16

theorem glp_set1_params_valid :
    glpModulus = 8383489 ∧
    glpDegree = 512 ∧
    glpBoundK = 32768 ∧
    glpOmegaVal = 16 ∧
    glpModulus - 1 = 8383488 ∧
    8383488 % 1024 = 0 ∧
    2 * glpDegree = 1024 ∧
    8383488 % (2 * glpDegree) = 0 ∧
    8383488 = 1024 * 8187 ∧
    2 ^ 23 - 2 ^ 13 + 1 = 8380417 ∧
    2 ^ 23 - 2 ^ 13 + 1 ≠ glpModulus ∧
    glpBoundK - glpOmegaVal = 32752 ∧
    0 < glpBoundK - glpOmegaVal := by
  decide

end VerifiedGLP12
