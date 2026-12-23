/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Disks.Basic

/-! # Contacts kept along a segment are parallel, and triangles move by homotheties -/

@[expose] public section


namespace Disks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If two discs stay in contact in both directions of a linear motion, their relative velocity
is parallel to the line of centres: `w = (s / R) • p`. -/
theorem parallel_of_contact {p w : E} {R s t : ℝ} (hR : 0 < R) (ht : 0 < t) (h0 : ‖p‖ = R)
    (h1 : ‖p + t • w‖ = R + t * s) (h2 : ‖p - t • w‖ = R - t * s) : w = (s / R) • p := by
  have a := norm_add_sq_real p (t • w)
  have b := norm_sub_sq_real p (t • w)
  rw [h1, h0, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at a
  rw [h2, h0, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at b
  have hw : ‖w‖ ^ 2 = s ^ 2 := by
    have : t ^ 2 * (‖w‖ ^ 2 - s ^ 2) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · linarith
  have hi : inner ℝ p w = R * s := by
    have : t * (inner ℝ p w - R * s) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ht.ne'
    · linarith
  have : ‖w - (s / R) • p‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, hi, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, h0, hw]
    field_simp; ring
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

/-- The centres of three mutually tangent discs of positive radii are not aligned. -/
theorem not_aligned {x y : E} {r₁ r₂ r₃ a b : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (h₃ : 0 < r₃)
    (hx : ‖x‖ = r₁ + r₂) (hy : ‖y‖ = r₂ + r₃) (hxy : ‖x + y‖ = r₁ + r₃)
    (h : a • x + b • y = 0) : a = 0 ∧ b = 0 := by
  have hy0 : y ≠ 0 := by rw [← norm_pos_iff, hy]; linarith
  have ha : a = 0 := by
    by_contra ha
    have e : x = (-(b / a)) • y := by
      have : a • (x + (b / a) • y) = 0 := by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ ha]; exact h
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 this).resolve_left ha)
    generalize -(b / a) = c at e
    have e' : x + y = (c + 1) • y := by rw [e]; module
    rw [e, norm_smul, hy, Real.norm_eq_abs] at hx
    rw [e', norm_smul, hy, Real.norm_eq_abs] at hxy
    rcases abs_cases c with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
      rcases abs_cases (c + 1) with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> rw [h5] at hx <;> rw [h7] at hxy <;>
      nlinarith
  refine ⟨ha, ?_⟩
  rw [ha, zero_smul, zero_add] at h
  exact (smul_eq_zero.1 h).resolve_right hy0

/-- Three mutually tangent discs whose contacts are kept move by one common homothety or
translation: radius velocities are proportional to radii, with the same factor as the centres. -/
theorem triangle_common_field {p w : Fin 3 → E} {r ρ : Fin 3 → ℝ} (hr : ∀ i, 0 < r i)
    (hc : ∀ i j, i ≠ j → ‖p i - p j‖ = r i + r j)
    (hP : ∀ i j, i ≠ j → w i - w j = ((ρ i + ρ j) / (r i + r j)) • (p i - p j)) :
    ∃ c : ℝ, (∀ i, ρ i = c * r i) ∧ ∀ i j, w i - w j = c • (p i - p j) := by
  have h01 := hP 0 1 (by decide)
  have h12 := hP 1 2 (by decide)
  have h02 := hP 0 2 (by decide)
  set a := (ρ 0 + ρ 1) / (r 0 + r 1) with ha
  set b := (ρ 1 + ρ 2) / (r 1 + r 2) with hb
  set c := (ρ 0 + ρ 2) / (r 0 + r 2) with hcd
  have hl : (a - c) • (p 0 - p 1) + (b - c) • (p 1 - p 2) = 0 := by
    have e : (a - c) • (p 0 - p 1) + (b - c) • (p 1 - p 2)
        = a • (p 0 - p 1) + b • (p 1 - p 2) - c • (p 0 - p 2) := by module
    rw [e, ← h01, ← h12, ← h02]; abel
  obtain ⟨hac, hbc⟩ := not_aligned (hr 0) (hr 1) (hr 2) (hc 0 1 (by decide)) (hc 1 2 (by decide))
    (by rw [sub_add_sub_cancel]; exact hc 0 2 (by decide)) hl
  have q0 := hr 0; have q1 := hr 1; have q2 := hr 2
  have e1 : ρ 0 + ρ 1 = c * (r 0 + r 1) := by
    rw [← sub_eq_zero.1 hac, ha]; field_simp
  have e2 : ρ 1 + ρ 2 = c * (r 1 + r 2) := by
    rw [← sub_eq_zero.1 hbc, hb]; field_simp
  have e3 : ρ 0 + ρ 2 = c * (r 0 + r 2) := by rw [hcd]; field_simp
  have hρ : ∀ i, ρ i = c * r i := by
    intro i; fin_cases i
    · change ρ 0 = c * r 0; linarith
    · change ρ 1 = c * r 1; linarith
    · change ρ 2 = c * r 2; linarith
  refine ⟨c, hρ, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij; simp
  · rw [hP i j hij, hρ i, hρ j, ← mul_add, mul_div_cancel_right₀]
    have := hr i; have := hr j; positivity

/-- The arithmetic of the classification: numbers of clusters touching no side (`p₀`, of which `k`
add a dimension), one side (`p₁`), two sides (`q`), more (`z`), and dimension `d` of the motions. -/
theorem cluster_count {p₀ k p₁ q z d : ℕ} (hd : 1 ≤ d) (hk : k ≤ p₀)
    (h4 : 3 * p₀ + 3 * p₁ + 2 * q + z ≤ 2 + 3 * d)
    (hz : 1 ≤ z → d ≤ k) (hq : 1 ≤ q → d ≤ 1 + k) (hp : 1 ≤ p₁ → d ≤ 2 + k)
    (hs : z = 0 → 4 ≤ p₁ + 2 * q) :
    p₁ = 0 ∧ k = p₀ ∧ ((z = 0 ∧ q = 2) ∨ (q = 0 ∧ z ≤ 2 ∧ 1 ≤ z ∧ 1 ≤ p₀)) := by
  rcases Nat.eq_zero_or_pos z with h | h
  · rcases Nat.eq_zero_or_pos q with h' | h'
    · have := hp (by have := hs h; omega); have := hs h; omega
    · have := hq h'; have := hs h; omega
  · have := hz h; omega

end Disks
