/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Disks.Segment
public import Disks.Positive

/-! # Infinitely many optimal configurations give a segment of them -/

@[expose] public section


open Set Filter Topology

namespace Disks

variable {n : ℕ}

/-- Indices of the constraints: radius and four sides for each disc, and pairs of discs. -/
abbrev Con (n : ℕ) := (Fin n) ⊕ (Fin n × Fin 2) ⊕ (Fin n × Fin 2) ⊕ {p : Fin n × Fin n // p.1 ≠ p.2}

/-- The slack of each constraint. -/
noncomputable def slack : Con n → Config n → ℝ
  | .inl i, z => (z i).2
  | .inr (.inl (i, k)), z => (z i).1 k - (z i).2
  | .inr (.inr (.inl (i, k))), z => 1 - (z i).2 - (z i).1 k
  | .inr (.inr (.inr p)), z => ‖(z p.1.1).1 - (z p.1.2).1‖ - ((z p.1.1).2 + (z p.1.2).2)

theorem feasible_iff (z : Config n) : Feasible z ↔ ∀ a, 0 ≤ slack a z := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ (i | ⟨i, k⟩ | ⟨i, k⟩ | ⟨⟨i, j⟩, hij⟩)
    · exact h1 i
    · exact sub_nonneg.2 (h2 i k)
    · have := h3 i k; simp only [slack]; linarith
    · have := h4 i j hij; rw [dist_eq_norm] at this; simp only [slack]; linarith
  · intro h
    refine ⟨fun i => h (.inl i), fun i k => sub_nonneg.1 (h (.inr (.inl (i, k)))),
      fun i k => ?_, fun i j hij => ?_⟩
    · have := h (.inr (.inr (.inl (i, k)))); simp only [slack] at this; linarith
    · have := h (.inr (.inr (.inr ⟨(i, j), hij⟩))); simp only [slack] at this
      rw [dist_eq_norm]; linarith

/-- The centre of disc `i`, as a linear map. -/
noncomputable def ctr (i : Fin n) : Config n →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ Plane ℝ).comp (ContinuousLinearMap.proj i)

/-- The radius of disc `i`, as a linear map. -/
noncomputable def rad (i : Fin n) : Config n →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ Plane ℝ).comp (ContinuousLinearMap.proj i)

/-- A coordinate of the centre of disc `i`, as a linear map. -/
noncomputable def crd (i : Fin n) (k : Fin 2) : Config n →L[ℝ] ℝ :=
  (EuclideanSpace.proj k).comp (ctr i)

theorem convexOn_clm (L : Config n →L[ℝ] ℝ) : ConvexOn ℝ univ (fun z => L z) :=
  L.toLinearMap.convexOn convex_univ

theorem slack_convex (a : Con n) : ConvexOn ℝ univ (slack a) := by
  rcases a with i | ⟨i, k⟩ | ⟨i, k⟩ | ⟨⟨i, j⟩, hij⟩
  · exact convexOn_clm (rad i)
  · exact convexOn_clm (crd i k - rad i)
  · have := (convexOn_clm (-rad i - crd i k)).add_const 1
    refine this.congr fun z _ => ?_
    change (-(z i).2 - (z i).1 k) + 1 = 1 - (z i).2 - (z i).1 k
    ring
  · have h1 : ConvexOn ℝ univ (fun z : Config n => ‖(ctr i - ctr j) z‖) :=
      (convexOn_norm (convex_univ (E := Plane))).comp_linearMap (ctr i - ctr j).toLinearMap
    have := h1.add (convexOn_clm (-(rad i + rad j)))
    refine this.congr fun z _ => ?_
    change ‖(z i).1 - (z j).1‖ + -((z i).2 + (z j).2) = _
    simp only [slack]; ring

theorem slack_differentiableAt {z : Config n} (hz : Feasible z) (hp : ∀ i, 0 < (z i).2)
    (a : Con n) : DifferentiableAt ℝ (slack a) z := by
  rcases a with i | ⟨i, k⟩ | ⟨i, k⟩ | ⟨⟨i, j⟩, hij⟩
  · exact (rad i).differentiableAt
  · exact (crd i k - rad i).differentiableAt
  · exact ((differentiableAt_const (1 : ℝ)).sub (rad i).differentiableAt).sub
      (crd i k).differentiableAt
  · have h0 : (ctr i - ctr j) z ≠ 0 := by
      intro h
      have h' : (z i).1 = (z j).1 := sub_eq_zero.1 h
      have := hz.apart i j hij
      rw [h', dist_self] at this
      linarith [hp i, hp j]
    exact ((ctr i - ctr j).differentiableAt.norm ℝ h0).sub (rad i + rad j).differentiableAt

/-- The sum of the radii, as a linear map. -/
noncomputable def totalL (n : ℕ) : Config n →L[ℝ] ℝ := ∑ i, rad i

theorem totalL_apply (z : Config n) : totalL n z = total z := by
  simp [totalL, total, rad]

theorem isCompact_feasible (n : ℕ) : IsCompact {z : Config n | Feasible z} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : {z : Config n | Feasible z} = ⋂ a, {z | 0 ≤ slack a z} := by
      ext z; simp [feasible_iff]
    rw [this]
    refine isClosed_iInter fun a => isClosed_le continuous_const ?_
    rcases a with i | ⟨i, k⟩ | ⟨i, k⟩ | ⟨⟨i, j⟩, hij⟩
    · exact (rad i).continuous
    · exact (crd i k - rad i).continuous
    · exact (continuous_const.sub (rad i).continuous).sub (crd i k).continuous
    · exact (ctr i - ctr j).continuous.norm.sub (rad i + rad j).continuous
  · refine isBounded_iff_forall_norm_le.2 ⟨2, fun z hz => ?_⟩
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    have a := hz.radius_nonneg i
    have b := hz.low i; have c := hz.high i
    have hr : (z i).2 ≤ 1 := by linarith [b 0, c 0]
    refine max_le ?_ ?_
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by norm_num)]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [b 0, b 1, c 0, c 1]
    · rw [Real.norm_eq_abs, abs_of_nonneg a]; linarith

/-- **Infinitely many optimal configurations if and only if a whole segment of them.** -/
theorem infinite_optimal_iff (n : ℕ) :
    (Optimal n).Infinite ↔ ∃ z v : Config n, v ≠ 0 ∧ ∃ ε > (0 : ℝ),
      ∀ t ∈ Icc (0 : ℝ) ε, z + t • v ∈ Optimal n := by
  constructor
  · intro h
    obtain ⟨z, hzF, hacc⟩ := h.exists_accPt_of_subset_isCompact (isCompact_feasible n)
      (fun z hz => hz.1)
    obtain ⟨z₁, hz₁⟩ := h.nonempty
    have hsum : ∀ w ∈ Optimal n, total w = total z₁ := fun w hw =>
      le_antisymm (hz₁.2 w hw.1) (hw.2 z₁ hz₁.1)
    have hclosed : total z = total z₁ := by
      have hc : IsClosed {w : Config n | total w = total z₁} := by
        have : Continuous fun w : Config n => total w := by
          simpa only [← totalL_apply] using (totalL n).continuous
        exact isClosed_eq this continuous_const
      exact hc.closure_subset_iff.2 (fun w hw => hsum w hw) (mem_closure_iff_clusterPt.2 hacc.clusterPt)
    have hz : z ∈ Optimal n := ⟨hzF, fun w hw => hclosed ▸ hz₁.2 w hw⟩
    have hacc' : AccPt z (𝓟 {w | (∀ a, 0 ≤ slack a w) ∧ totalL n w = totalL n z}) := by
      refine hacc.mono (principal_mono.2 fun w hw => ⟨(feasible_iff w).1 hw.1, ?_⟩)
      rw [totalL_apply, totalL_apply, hsum w hw, hclosed]
    obtain ⟨v, hv, ε, hε, H⟩ := segment_of_accPt slack_convex
      (slack_differentiableAt hz.1 (radius_pos hz)) ((feasible_iff z).1 hz.1) hacc'
    refine ⟨z, v, hv, ε, hε, fun t ht => ⟨(feasible_iff _).2 (H t ht).1, fun w hw => ?_⟩⟩
    have := (H t ht).2
    rw [totalL_apply, totalL_apply] at this
    rw [this]; exact hz.2 w hw
  · rintro ⟨z, v, hv, ε, hε, H⟩
    refine Set.Infinite.mono (s := (fun t : ℝ => z + t • v) '' Icc 0 ε) ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩; exact H t ht
    · refine (Icc_infinite hε).image fun s _ t _ hst => ?_
      exact smul_left_injective ℝ hv (add_left_cancel hst)

end Disks
