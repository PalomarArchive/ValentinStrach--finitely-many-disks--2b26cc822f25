/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Disks.Basic

/-! # In an optimal configuration all radii are positive -/

@[expose] public section


open Set Filter Topology

namespace Disks

/-- The point `(d, d)`. -/
noncomputable def diag (d : ℝ) : Plane := !₂[d, d]

theorem dist_diag_sq (p : Plane) (d : ℝ) :
    dist (diag d) p ^ 2 = (d - p 0) ^ 2 + (d - p 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [diag, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- A small disc fits in the corner next to any given disc of the square. -/
theorem corner_free (p : Plane) (r : ℝ) (hr : 0 ≤ r) (h0 : r ≤ p 0) (h1 : r ≤ p 1) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), d + r ≤ dist (diag d) p := by
  have key : ∀ d : ℝ, 0 < d → (d + r) ^ 2 ≤ (d - p 0) ^ 2 + (d - p 1) ^ 2 →
      d + r ≤ dist (diag d) p := by
    intro d hd h
    rw [← dist_diag_sq] at h
    exact (sq_le_sq₀ (by linarith) dist_nonneg).1 h
  by_cases h : p 0 = 0 ∧ p 1 = 0
  · have : r = 0 := by linarith [h.1]
    filter_upwards [self_mem_nhdsWithin] with d hd
    refine key d hd ?_
    rw [h.1, h.2, this]; nlinarith [sq_nonneg d]
  · have hlt : r ^ 2 < p 0 ^ 2 + p 1 ^ 2 := by
      rcases hr.lt_or_eq with hr | rfl
      · nlinarith
      · by_contra hc
        have a := sq_nonneg (p 0); have b := sq_nonneg (p 1)
        exact h ⟨by nlinarith, by nlinarith⟩
    have hc : ContinuousAt (fun d : ℝ => (d - p 0) ^ 2 + (d - p 1) ^ 2 - (d + r) ^ 2) 0 := by
      fun_prop
    have he := hc.eventually (lt_mem_nhds (a := 0) (by simpa using hlt))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds he] with d hd hd'
    exact key d hd (by linarith)

theorem radius_pos {n : ℕ} {z : Config n} (hz : z ∈ Optimal n) (i : Fin n) : 0 < (z i).2 := by
  by_contra hi
  have hi0 : (z i).2 = 0 := le_antisymm (not_lt.1 hi) (hz.1.radius_nonneg i)
  have hall : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ j, d + (z j).2 ≤ dist (diag d) (z j).1 :=
    eventually_all.2 fun j =>
      corner_free _ _ (hz.1.radius_nonneg j) (hz.1.low j 0) (hz.1.low j 1)
  obtain ⟨d, hd, hd'⟩ := (hall.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  let w : Config n := Function.update z i (diag d, d)
  have hwi : w i = (diag d, d) := Function.update_self ..
  have hwj : ∀ j, j ≠ i → w j = z j := fun j hj => Function.update_of_ne hj ..
  have hw : Feasible w := by
    constructor
    · intro j
      by_cases hj : j = i
      · subst hj; rw [hwi]; exact hd'.1.le
      · rw [hwj j hj]; exact hz.1.radius_nonneg j
    · intro j k
      by_cases hj : j = i
      · subst hj; rw [hwi]; fin_cases k <;> simp [diag]
      · rw [hwj j hj]; exact hz.1.low j k
    · intro j k
      by_cases hj : j = i
      · subst hj; rw [hwi]; have := hd'.2; fin_cases k <;> simp [diag] <;> linarith
      · rw [hwj j hj]; exact hz.1.high j k
    · intro j k hjk
      by_cases hj : j = i
      · subst hj; rw [hwi, hwj k hjk.symm]; exact hd k
      · by_cases hk : k = i
        · subst hk; rw [hwi, hwj j hj, dist_comm, add_comm]; exact hd j
        · rw [hwj j hj, hwj k hk]; exact hz.1.apart j k hjk
  have hlt : total z < total w := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · by_cases hj : j = i
      · subst hj; rw [hwi, hi0]; exact hd'.1.le
      · rw [hwj j hj]
    · rw [hwi, hi0]; exact hd'.1
  exact absurd (hz.2 w hw) (not_le.2 hlt)

end Disks
