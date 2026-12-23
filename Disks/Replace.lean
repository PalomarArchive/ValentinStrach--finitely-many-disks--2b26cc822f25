/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Disks.Basic

/-! # Two large corner discs with all other discs in their pockets are not optimal -/

@[expose] public section


namespace Disks

/-- `(1 - 1 / √2) ^ 2`, the radius of the replacing disc. -/
noncomputable def tau : ℝ := (3 - 2 * √2) / 2

theorem tau_pos : 0 < tau := by
  unfold tau
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

theorem tau_lt : tau < 1 / 4 := by
  unfold tau
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- `t = (3 - 2√2) / 2` is a root of `(1/2 - t)² = 2t`. -/
theorem tau_eq : (1 / 2 - tau) ^ 2 = 2 * tau := by
  unfold tau
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem dist_sq (p q : Plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem le_dist_of_sq {p q : Plane} {d : ℝ} (h : d ^ 2 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) :
    d ≤ dist p q := by
  rw [← dist_sq] at h
  exact le_of_sq_le_sq h dist_nonneg

/-- The new disc does not meet a corner disc of radius at most `1/2`. -/
theorem corner_gap {u : ℝ} (h0 : 0 ≤ u) (h : u ≤ 1 / 2) : 4 * u * tau ≤ (1 - u - tau) ^ 2 := by
  have := tau_eq; have := tau_lt; have := tau_pos
  nlinarith

/-- A disc in the pocket behind a corner disc of radius `u < 1/2` has radius less than `tau`. -/
theorem pocket_lt {u v x y : ℝ} (hu : 0 < u) (h : u < 1 / 2)
    (hx : v ≤ x) (hy : v ≤ y) (hx' : x + v ≤ u) (hy' : y + v ≤ u)
    (hd : (u + v) ^ 2 ≤ (u - x) ^ 2 + (u - y) ^ 2) : v < tau := by
  have e : (u - x) ^ 2 + (u - y) ^ 2 ≤ 2 * (u - v) ^ 2 := by nlinarith
  by_contra hc
  have := tau_pos; have := tau_lt; have := tau_eq
  push Not at hc
  -- `(u+v)² ≤ 2(u-v)²` reads `u² - 6uv + v² ≥ 0`
  have f : 0 ≤ u ^ 2 - 6 * u * v + v ^ 2 := by nlinarith
  have g : v ≤ u / 2 := by linarith
  have w : 2 * tau * u < v := by nlinarith
  have q : (2 * tau * u) ^ 2 - 6 * u * (2 * tau * u) + u ^ 2 = 0 := by
    linear_combination 4 * u ^ 2 * (this)
  have k : (v - 2 * tau * u) * (6 * u - v - 2 * tau * u) > 0 :=
    mul_pos (by linarith) (by nlinarith)
  nlinarith

/-- **Replacement.** Two corner discs of radii less than `1/2` at opposite corners, and every other
disc in one of the two corner squares: with a third disc, the configuration is not optimal. -/
theorem not_optimal_of_diagonal {n : ℕ} {z : Config n} {a b i : Fin n}
    (hia : i ≠ a) (hib : i ≠ b) (ha : (z a).2 < 1 / 2) (hb : (z b).2 < 1 / 2)
    (ca : ∀ k, (z a).1 k = (z a).2) (cb : ∀ k, (z b).1 k = 1 - (z b).2)
    (hp : ∀ j, j ≠ a → j ≠ b → (∀ k, (z j).1 k + (z j).2 ≤ (z a).2) ∨
      ∀ k, 1 - (z b).2 ≤ (z j).1 k - (z j).2) : z ∉ Optimal n := by
  intro hz
  have t0 := tau_pos; have t1 := tau_lt
  have ra := hz.1.radius_nonneg a; have rb := hz.1.radius_nonneg b
  have hi : (z i).2 < tau := by
    have r := hz.1.radius_nonneg i
    rcases hp i hia hib with h | h
    · have hd := pow_le_pow_left₀ (by linarith) (hz.1.apart a i hia.symm) 2
      rw [dist_sq, ca, ca] at hd
      rcases ra.lt_or_eq with h0 | h0
      · exact pocket_lt h0 ha (hz.1.low i 0) (hz.1.low i 1) (h 0) (h 1) hd
      · linarith [h 0, hz.1.low i 0]
    · have hd := pow_le_pow_left₀ (by linarith) (hz.1.apart b i hib.symm) 2
      rw [dist_sq, cb, cb] at hd
      rcases rb.lt_or_eq with h0 | h0
      · refine pocket_lt (x := 1 - (z i).1 0) (y := 1 - (z i).1 1) h0 hb ?_ ?_ ?_ ?_ ?_
        · linarith [hz.1.high i 0]
        · linarith [hz.1.high i 1]
        · linarith [h 0]
        · linarith [h 1]
        · nlinarith
      · linarith [h 0, hz.1.high i 0]
  let c : Plane := !₂[tau, 1 - tau]
  have c0 : c 0 = tau := rfl
  have c1 : c 1 = 1 - tau := rfl
  have hall : ∀ j, j ≠ i → tau + (z j).2 ≤ dist c (z j).1 := by
    intro j hji
    apply le_dist_of_sq
    rw [c0, c1]
    by_cases hja : j = a
    · subst hja; rw [ca, ca]; nlinarith [corner_gap ra ha.le]
    by_cases hjb : j = b
    · subst hjb; rw [cb, cb]; nlinarith [corner_gap rb hb.le]
    have r := hz.1.radius_nonneg j
    rcases hp j hja hjb with h | h
    · have : tau + (z j).2 ≤ 1 - tau - (z j).1 1 := by linarith [h 1]
      nlinarith [sq_nonneg (tau - (z j).1 0)]
    · have : tau + (z j).2 ≤ (z j).1 0 - tau := by linarith [h 0]
      nlinarith [sq_nonneg (1 - tau - (z j).1 1)]
  let w : Config n := Function.update z i (c, tau)
  have hwi : w i = (c, tau) := Function.update_self ..
  have hwj : ∀ j, j ≠ i → w j = z j := fun j hj => Function.update_of_ne hj ..
  have hw : Feasible w := by
    constructor
    · intro j
      by_cases hj : j = i
      · subst hj; rw [hwi]; exact t0.le
      · rw [hwj j hj]; exact hz.1.radius_nonneg j
    · intro j k
      by_cases hj : j = i
      · subst hj; rw [hwi]; fin_cases k
        · exact c0.ge
        · change tau ≤ c 1; linarith
      · rw [hwj j hj]; exact hz.1.low j k
    · intro j k
      by_cases hj : j = i
      · subst hj; rw [hwi]; fin_cases k
        · change c 0 ≤ 1 - tau; linarith
        · exact c1.le
      · rw [hwj j hj]; exact hz.1.high j k
    · intro j k hjk
      by_cases hj : j = i
      · subst hj; rw [hwi, hwj k hjk.symm]; exact hall k hjk.symm
      · by_cases hk : k = i
        · subst hk; rw [hwi, hwj j hj, dist_comm, add_comm]; exact hall j hj
        · rw [hwj j hj, hwj k hk]; exact hz.1.apart j k hjk
  have hlt : total z < total w := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · by_cases hj : j = i
      · subst hj; rw [hwi]; exact hi.le
      · rw [hwj j hj]
    · rw [hwi]; exact hi
  exact absurd (hz.2 w hw) (not_le.2 hlt)

end Disks
