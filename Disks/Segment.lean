/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Infinitely many optima give a segment of optima

A general statement for finitely many differentiable convex constraints `0 ≤ g a` and a linear objective.
-/

@[expose] public section


open Filter Topology Set

namespace Disks

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A convex function lies above its tangent at a point of differentiability. -/
theorem convex_above_tangent {f : V → ℝ} {L : V →L[ℝ] ℝ} {z : V}
    (hf : ConvexOn ℝ univ f) (hd : HasFDerivAt f L z) (w : V) : f z + L w ≤ f (z + w) := by
  have hl : HasDerivAt (fun t : ℝ => f (z + t • w)) (L w) 0 := hd.hasLineDerivAt w
  have ht := hl.tendsto_slope_zero_right
  have : L w ≤ f (z + w) - f z := by
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hc := hf.2 (mem_univ z) (mem_univ (z + w)) (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le
      (by ring)
    have e : (1 - t) • z + t • (z + w) = z + t • w := by module
    rw [e] at hc
    simp only [smul_eq_mul] at hc
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [inv_mul_le_iff₀ ht.1]
    nlinarith
  linarith

/-- If a point is a limit of other points with the same constraints and the same objective value,
then it is an end point of a segment of such points. -/
theorem segment_of_accPt [ProperSpace V] {ι : Type*} [Finite ι] {g : ι → V → ℝ}
    {c : V →L[ℝ] ℝ} {z : V} (hconv : ∀ a, ConvexOn ℝ univ (g a))
    (hd : ∀ a, DifferentiableAt ℝ (g a) z) (hz : ∀ a, 0 ≤ g a z)
    (acc : AccPt z (𝓟 {w | (∀ a, 0 ≤ g a w) ∧ c w = c z})) :
    ∃ v ≠ 0, ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) ε,
      (∀ a, 0 ≤ g a (z + t • v)) ∧ c (z + t • v) = c z := by
  rw [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt, mem_closure_iff_seq_limit] at acc
  obtain ⟨u, hu, hlim⟩ := acc
  have hne : ∀ k, u k - z ≠ 0 := fun k => sub_ne_zero.2 (hu k).2
  have hpos : ∀ k, 0 < ‖u k - z‖ := fun k => norm_pos_iff.2 (hne k)
  obtain ⟨v, hv, φ, hφ, hv'⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq
    (x := fun k => ‖u k - z‖⁻¹ • (u k - z)) (fun k => by
      simp [norm_smul, inv_mul_cancel₀ (hpos k).ne'])
  have hv0 : v ≠ 0 := by
    rintro rfl; simp at hv
  have hcv : c v = 0 := by
    have h1 : Tendsto (fun k => c (‖u (φ k) - z‖⁻¹ • (u (φ k) - z))) atTop (𝓝 (c v)) :=
      (c.continuous.tendsto v).comp hv'
    have h2 : (fun k => c (‖u (φ k) - z‖⁻¹ • (u (φ k) - z))) = fun _ => 0 := by
      funext k
      have := (hu (φ k)).1.2
      simp [map_sub, this]
    rw [h2] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  have hstep : ∀ a, ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) ε, 0 ≤ g a (z + t • v) := by
    intro a
    rcases (hz a).lt_or_eq with h | h
    · have hco : ContinuousAt (fun t : ℝ => g a (z + t • v)) 0 := by
        have h2 : ContinuousAt (g a) (z + (0 : ℝ) • v) := by simpa using (hd a).continuousAt
        exact ContinuousAt.comp (f := fun t : ℝ => z + t • v) h2 (by fun_prop)
      have := hco.eventually (lt_mem_nhds (by simpa using h))
      obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 this
      refine ⟨ε / 2, by positivity, fun t ht => (hb ?_).le⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2]
    · have hD := (hd a).hasFDerivAt
      have hder : 0 ≤ fderiv ℝ (g a) z v := by
        have h0 : Tendsto (fun k => u (φ k) - z) atTop (𝓝 0) := by
          simpa using (hlim.comp hφ.tendsto_atTop).sub_const z
        have ho := (hasFDerivAt_iff_tendsto.1 hD).comp (hlim.comp hφ.tendsto_atTop)
        have h1 : Tendsto (fun k => fderiv ℝ (g a) z (‖u (φ k) - z‖⁻¹ • (u (φ k) - z))) atTop
            (𝓝 (fderiv ℝ (g a) z v)) := ((fderiv ℝ (g a) z).continuous.tendsto v).comp hv'
        have h2 := h1.add ho
        rw [add_zero] at h2
        refine ge_of_tendsto' h2 fun k => ?_
        have hk := (hu (φ k)).1.1 a
        have hi : 0 ≤ ‖u (φ k) - z‖⁻¹ := by positivity
        simp only [Function.comp, map_smul, smul_eq_mul, ← h, sub_zero]
        rw [← mul_add]
        refine mul_nonneg hi ?_
        have := le_abs_self (g a (u (φ k)) - fderiv ℝ (g a) z (u (φ k) - z))
        rw [Real.norm_eq_abs]
        linarith
      refine ⟨1, one_pos, fun t ht => ?_⟩
      have := convex_above_tangent (hconv a) hD (t • v)
      rw [map_smul, smul_eq_mul, ← h] at this
      nlinarith [mul_nonneg ht.1 hder]
  choose e he hall using hstep
  obtain ⟨ε, hε, hle⟩ : ∃ ε > 0, ∀ a, ε ≤ e a := by
    cases nonempty_fintype ι
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun a => h.elim a⟩
    · obtain ⟨b, hb⟩ := Finite.exists_min e
      exact ⟨e b, he b, hb⟩
  exact ⟨v, hv0, ε, hε, fun t ht => ⟨fun a => hall a t ⟨ht.1, ht.2.trans (hle a)⟩, by simp [hcv]⟩⟩

end Disks
