/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Disks.Infinite

/-! # Two discs: the maximum is `2 - √2` and it has infinitely many solutions -/

@[expose] public section


open Set

namespace Disks

theorem total_two_le {z : Config 2} (hz : Feasible z) : total z ≤ 2 - √2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : 1 ≤ √2 := by nlinarith [Real.sqrt_nonneg 2]
  have hd := hz.apart 0 1 (by decide)
  have h0 := hz.radius_nonneg 0; have h1 := hz.radius_nonneg 1
  have hs := pow_le_pow_left₀ (by linarith) hd 2
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs] at hs
  have side : ∀ k : Fin 2, ((z 0).1 k - (z 1).1 k) ^ 2 ≤ (1 - (z 0).2 - (z 1).2) ^ 2 := by
    intro k
    refine sq_le_sq' ?_ ?_
    · linarith [hz.low 0 k, hz.high 1 k]
    · linarith [hz.high 0 k, hz.low 1 k]
  have hT : (z 0).2 + (z 1).2 ≤ 1 := by
    linarith [hz.low 0 0, hz.high 0 0, hz.low 1 0, hz.high 1 0]
  have e : total z = (z 0).2 + (z 1).2 := Fin.sum_univ_two _
  rw [e]
  by_contra hc
  push Not at hc
  nlinarith [side 0, side 1]

/-- A one-parameter family of two tangent discs at opposite corners. -/
noncomputable def pair (t : ℝ) : Config 2 :=
  ![(!₂[1 - √2 / 2 + t, 1 - √2 / 2 + t], 1 - √2 / 2 + t),
    (!₂[√2 / 2 + t, √2 / 2 + t], 1 - √2 / 2 - t)]

theorem pair_optimal {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 5) : pair t ∈ Optimal 2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have a : (1.41 : ℝ) < √2 := by nlinarith [Real.sqrt_nonneg 2]
  have b : √2 < 1.42 := by nlinarith [Real.sqrt_nonneg 2]
  have hd : dist (pair t 0).1 (pair t 1).1 = 2 - √2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    simp only [pair, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply]
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by linarith)]
    nlinarith
  have r0 : (pair t 0).2 = 1 - √2 / 2 + t := rfl
  have r1 : (pair t 1).2 = 1 - √2 / 2 - t := rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun w hw => (total_two_le hw).trans (le_of_eq ?_)⟩
  · intro i; fin_cases i
    · change 0 ≤ 1 - √2 / 2 + t; linarith
    · change 0 ≤ 1 - √2 / 2 - t; linarith
  · intro i k; fin_cases i <;> fin_cases k <;> simp [pair] <;> linarith
  · intro i k; fin_cases i <;> fin_cases k <;> simp [pair] <;> linarith
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change (pair t 0).2 + (pair t 1).2 ≤ dist (pair t 0).1 (pair t 1).1
      rw [hd, r0, r1]; linarith
    · change (pair t 1).2 + (pair t 0).2 ≤ dist (pair t 1).1 (pair t 0).1
      rw [dist_comm, hd, r0, r1]; linarith
    · exact absurd rfl hij
  · rw [total, Fin.sum_univ_two, r0, r1]; ring

/-- Two discs have infinitely many optimal configurations. -/
theorem infinite_optimal_two : (Optimal 2).Infinite := by
  refine Set.Infinite.mono (s := pair '' Icc 0 (1 / 5)) ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩; exact pair_optimal ht.1 ht.2
  · refine (Icc_infinite (by norm_num)).image fun s _ t _ h => ?_
    have : (pair s 0).2 = (pair t 0).2 := by rw [h]
    have r : ∀ x, (pair x 0).2 = 1 - √2 / 2 + x := fun _ => rfl
    rw [r, r] at this; linarith

end Disks
