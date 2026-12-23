/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Disks.Infinite
public import Disks.Rigid
public import Disks.Count
public import Disks.Cross

/-!
# Motions around an optimal configuration with as few contacts as possible
-/

@[expose] public section


open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace Disks

variable {n : ℕ} {z : Config n}

/-- Scalar product in coordinates. -/
def dotp (u v : Plane) : ℝ := u 0 * v 0 + u 1 * v 1

/-- Velocities which, to first order, do not break any contact constraint. -/
def Cone (z w : Config n) : Prop :=
  (∀ i j, Tan z i j → ((z i).2 + (z j).2) * ((w i).2 + (w j).2)
      ≤ dotp ((z i).1 - (z j).1) ((w i).1 - (w j).1)) ∧
    ∀ i s, Touch z i s → (w i).2 ≤ if s.2 then -(w i).1 s.1 else (w i).1 s.1

/-- Velocities which keep all the contacts to first order. -/
def Keep (z w : Config n) : Prop :=
  (∀ i j, Tan z i j → ((z i).2 + (z j).2) * ((w i).2 + (w j).2)
      = dotp ((z i).1 - (z j).1) ((w i).1 - (w j).1)) ∧
    ∀ i s, Touch z i s → (w i).2 = if s.2 then -(w i).1 s.1 else (w i).1 s.1

theorem Keep.cone {w : Config n} (h : Keep z w) : Cone z w :=
  ⟨fun i j hij => (h.1 i j hij).le, fun i s hs => (h.2 i s hs).le⟩

theorem Keep.neg {w : Config n} (h : Keep z w) : Keep z (-w) := by
  refine ⟨fun i j hij => ?_, fun i s hs => ?_⟩
  · have := h.1 i j hij
    simp only [dotp, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg, PiLp.sub_apply, PiLp.neg_apply] at *
    linarith
  · have := h.2 i s hs
    simp only [Pi.neg_apply, Prod.fst_neg, Prod.snd_neg, PiLp.neg_apply]
    split_ifs at * <;> linarith

theorem mv_r (z w : Config n) (t : ℝ) (i : Fin n) : ((z + t • w) i).2 = (z i).2 + t * (w i).2 := by
  simp
theorem mv_c (z w : Config n) (t : ℝ) (i : Fin n) (k : Fin 2) :
    ((z + t • w) i).1 k = (z i).1 k + t * (w i).1 k := by simp
theorem mv_total (z w : Config n) (t : ℝ) : total (z + t • w) = total z + t * total w := by
  rw [← totalL_apply, ← totalL_apply, ← totalL_apply, map_add, map_smul, smul_eq_mul]

theorem dist_mv (z w : Config n) (t : ℝ) (i j : Fin n) :
    dist ((z + t • w) i).1 ((z + t • w) j).1 ^ 2 = dist (z i).1 (z j).1 ^ 2
      + 2 * t * dotp ((z i).1 - (z j).1) ((w i).1 - (w j).1)
      + t ^ 2 * dotp ((w i).1 - (w j).1) ((w i).1 - (w j).1) := by
  rw [dist_sq, dist_sq, mv_c, mv_c, mv_c, mv_c]
  simp only [dotp, PiLp.sub_apply]; ring

/-- Convexity of the distance. -/
theorem dist_mv_ge {w : Config n} {t : ℝ} {i j : Fin n} (hR : 0 < (z i).2 + (z j).2)
    (h : Tan z i j) : ((z i).2 + (z j).2) ^ 2 + t * dotp ((z i).1 - (z j).1) ((w i).1 - (w j).1) ≤
      ((z i).2 + (z j).2) * dist ((z + t • w) i).1 ((z + t • w) j).1 := by
  have e := dist_mv z w t i j
  rw [h.2] at e
  have s := h.sq
  set R := (z i).2 + (z j).2
  set d := dist ((z + t • w) i).1 ((z + t • w) j).1
  have d0 : 0 ≤ d := dist_nonneg
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, e]
  simp only [dotp, PiLp.sub_apply] at *
  rw [← s]
  nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg (((z i).1 0 - (z j).1 0) * ((w i).1 1 - (w j).1 1)
    - ((z i).1 1 - (z j).1 1) * ((w i).1 0 - (w j).1 0)))]

theorem cone_ev (hz : Feasible z) (hp : ∀ i, 0 < (z i).2) {w : Config n} (h : Cone z w) :
    ∀ᶠ t in 𝓝[≥] (0 : ℝ), Feasible (z + t • w) := by
  have pos : ∀ᶠ t in 𝓝[≥] (0 : ℝ), 0 ≤ t := eventually_mem_nhdsWithin
  have a1 : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ i, 0 ≤ (z i).2 + t * (w i).2 :=
    eventually_all.2 fun i => nhdsWithin_le_nhds <| by
      have c : ContinuousAt (fun t : ℝ => (z i).2 + t * (w i).2) 0 := by fun_prop
      filter_upwards [c.eventually (lt_mem_nhds (a := 0) (by simpa using hp i))] with t ht
        using ht.le
  have a2 : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ i k,
      (z i).2 + t * (w i).2 ≤ (z i).1 k + t * (w i).1 k := by
    refine eventually_all.2 fun i => eventually_all.2 fun k => ?_
    rcases (hz.low i k).lt_or_eq with l | l
    · refine nhdsWithin_le_nhds ?_
      have c : ContinuousAt (fun t : ℝ => (z i).1 k + t * (w i).1 k - ((z i).2 + t * (w i).2)) 0 := by
        fun_prop
      filter_upwards [c.eventually (lt_mem_nhds (a := 0) (by simpa using l))] with t ht
      linarith
    · have := h.2 i (k, false) (by simpa [Touch] using l.symm)
      simp only [Bool.false_eq_true, ite_false] at this
      filter_upwards [pos] with t ht
      nlinarith
  have a3 : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ i k,
      (z i).1 k + t * (w i).1 k ≤ 1 - ((z i).2 + t * (w i).2) := by
    refine eventually_all.2 fun i => eventually_all.2 fun k => ?_
    rcases (hz.high i k).lt_or_eq with l | l
    · refine nhdsWithin_le_nhds ?_
      have c : ContinuousAt (fun t : ℝ => 1 - ((z i).2 + t * (w i).2) - ((z i).1 k + t * (w i).1 k)) 0 := by
        fun_prop
      filter_upwards [c.eventually (lt_mem_nhds (a := 0) (by simpa using l))] with t ht
      linarith
    · have := h.2 i (k, true) (by simpa [Touch] using l)
      simp only [ite_true] at this
      filter_upwards [pos] with t ht
      nlinarith
  have a4 : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ i j, i ≠ j →
      ((z + t • w) i).2 + ((z + t • w) j).2 ≤ dist ((z + t • w) i).1 ((z + t • w) j).1 := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    rcases (hz.apart i j hij).lt_or_eq with l | l
    · refine nhdsWithin_le_nhds ?_
      have c : ContinuousAt (fun t : ℝ => dist ((z + t • w) i).1 ((z + t • w) j).1
          - (((z + t • w) i).2 + ((z + t • w) j).2)) 0 := by
        simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
          Prod.smul_snd]
        fun_prop
      filter_upwards [c.eventually (lt_mem_nhds (a := 0) (by simpa using l))] with t ht _
      linarith
    · have t1 : Tan z i j := ⟨hij, l.symm⟩
      have := h.1 i j t1
      have R : 0 < (z i).2 + (z j).2 := add_pos (hp i) (hp j)
      filter_upwards [pos] with t ht _
      have g := dist_mv_ge (w := w) (t := t) R t1
      rw [mv_r, mv_r]
      have m := mul_le_mul_of_nonneg_left this ht
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_left hc R
      nlinarith
  filter_upwards [a1, a2, a3, a4] with t h1 h2 h3 h4
  exact ⟨fun i => by rw [mv_r]; exact h1 i, fun i k => by rw [mv_r, mv_c]; exact h2 i k,
    fun i k => by rw [mv_r, mv_c]; exact h3 i k, h4⟩

theorem contacts_ev (z w : Config n) : ∀ᶠ t in 𝓝 (0 : ℝ),
    (∀ i j, Tan (z + t • w) i j → Tan z i j) ∧ ∀ i s, Touch (z + t • w) i s → Touch z i s := by
  refine Eventually.and ?_ ?_
  · refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h : Tan z i j
    · exact Eventually.of_forall fun _ _ => h
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h.1
    have c : ContinuousAt (fun t : ℝ => dist ((z + t • w) i).1 ((z + t • w) j).1
          - (((z + t • w) i).2 + ((z + t • w) j).2)) 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
        Prod.smul_snd]
      fun_prop
    filter_upwards [c.eventually_ne (y := 0) (by
      simp only [zero_smul, add_zero]
      exact sub_ne_zero.2 fun e => h ⟨hij, e⟩)] with t ht h'
    exact absurd (sub_eq_zero.2 h'.2) ht
  · refine eventually_all.2 fun i => eventually_all.2 fun ⟨k, b⟩ => ?_
    by_cases h : Touch z i (k, b)
    · exact Eventually.of_forall fun _ _ => h
    unfold Touch at h ⊢
    simp only [mv_r, mv_c] at h ⊢
    cases b
    · simp only [Bool.false_eq_true, ite_false] at h ⊢
      have c : ContinuousAt (fun t : ℝ => (z i).1 k + t * (w i).1 k - ((z i).2 + t * (w i).2)) 0 := by
        fun_prop
      filter_upwards [c.eventually_ne (y := 0) (by simpa [sub_eq_zero] using h)] with t ht h'
      exact absurd (sub_eq_zero.2 h') ht
    · simp only [ite_true] at h ⊢
      have c : ContinuousAt (fun t : ℝ => (z i).1 k + t * (w i).1 k - (1 - ((z i).2 + t * (w i).2))) 0 := by
        fun_prop
      filter_upwards [c.eventually_ne (y := 0) (by simpa [sub_eq_zero] using h)] with t ht h'
      exact absurd (sub_eq_zero.2 h') ht

theorem total_nonpos (hz : z ∈ Optimal n) (hp : ∀ i, 0 < (z i).2) {w : Config n} (h : Cone z w) :
    total w ≤ 0 := by
  obtain ⟨t, h1, h2⟩ := (((cone_ev hz.1 hp h).filter_mono
    (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)).and
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
  have := hz.2 _ h1
  rw [mv_total] at this
  have h2 : 0 < t := h2
  by_contra hc
  push Not at hc
  nlinarith [mul_pos h2 hc]

theorem Keep.total {w : Config n} (h : Keep z w) (hz : z ∈ Optimal n) (hp : ∀ i, 0 < (z i).2) :
    total w = 0 := by
  have a := total_nonpos hz hp h.cone
  have b := total_nonpos hz hp h.neg.cone
  have : Disks.total (-w) = - Disks.total w := by simp [Disks.total]
  linarith

/-- The start of a segment of optimal configurations. -/
def Seg (z : Config n) : Prop :=
  ∃ v : Config n, v ≠ 0 ∧ ∃ ε > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) ε, z + t • v ∈ Optimal n

theorem Seg.opt (h : Seg z) : z ∈ Optimal n := by
  obtain ⟨v, -, ε, he, H⟩ := h
  simpa using H 0 ⟨le_rfl, he.le⟩

theorem contacts_eq {z z' : Config n} (h1 : ∀ i j, Tan z' i j → Tan z i j)
    (h2 : ∀ i s, Touch z' i s → Touch z i s) (hc : contacts z ≤ contacts z') :
    (∀ i j, Tan z i j → Tan z' i j) ∧ ∀ i s, Touch z i s → Touch z' i s := by
  classical
  unfold contacts at hc
  have s1 : (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ Tan z' p.1 p.2) ⊆
      univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ Tan z p.1 p.2 := fun p hp => by
    simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact ⟨hp.1, h1 _ _ hp.2⟩
  have s2 : (univ.filter fun p : Fin n × Side => Touch z' p.1 p.2) ⊆
      univ.filter fun p : Fin n × Side => Touch z p.1 p.2 := fun p hp => by
    simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact h2 _ _ hp
  have c1 := card_le_card s1; have c2 := card_le_card s2
  have e1 := eq_of_subset_of_card_le s1 (by omega)
  have e2 := eq_of_subset_of_card_le s2 (by omega)
  have lt : ∀ i j, i < j → Tan z i j → Tan z' i j := fun i j hij h => by
    have : (i, j) ∈ univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ Tan z p.1 p.2 := by
      simp [hij, h]
    rw [← e1] at this
    simpa [hij] using this
  refine ⟨fun i j h => ?_, fun i s h => ?_⟩
  · rcases lt_or_gt_of_ne h.1 with l | l
    · exact lt i j l h
    · exact (lt j i l h.symm).symm
  · have : (i, s) ∈ univ.filter fun p : Fin n × Side => Touch z p.1 p.2 := by simp [h]
    rw [← e2] at this
    simpa using this

/-- All contacts are kept along a motion of zero total. -/
theorem persist (hz : z ∈ Optimal n) (hp : ∀ i, 0 < (z i).2)
    (hmin : ∀ z' : Config n, Seg z' → contacts z ≤ contacts z') {w : Config n} (h : Cone z w)
    (h0 : total w = 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∀ i j, Tan z i j → Tan (z + t • w) i j) ∧ ∀ i s, Touch z i s → Touch (z + t • w) i s := by
  by_cases hw : w = 0
  · subst hw; simp
  obtain ⟨d, d0, hd⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (cone_ev hz.1 hp h)
  have d0 : 0 < d := d0
  have ev := (contacts_ev z w).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [ev, Ioo_mem_nhdsGT d0] with t ht hdt
  refine contacts_eq ht.1 ht.2 (hmin _ ⟨w, hw, d - t, by linarith [hdt.2], fun s hs => ?_⟩)
  have e : z + t • w + s • w = z + (t + s) • w := by module
  rw [e]
  refine ⟨hd ⟨by linarith [hdt.1, hs.1], by linarith [hs.2]⟩, fun u hu => ?_⟩
  rw [mv_total, h0, mul_zero, add_zero]; exact hz.2 u hu

/-- An optimal configuration at the start of a segment, with as few contacts as possible. -/
structure Crit (z : Config n) : Prop where
  opt : z ∈ Optimal n
  keep : ∀ w, Cone z w → total w = 0 → Keep z w
  par : ∀ w, Keep z w → ∀ i j, Tan z i j →
    (w i).1 - (w j).1 = (((w i).2 + (w j).2) / ((z i).2 + (z j).2)) • ((z i).1 - (z j).1)
  ne : ∃ w, w ≠ 0 ∧ Keep z w

theorem cone_of_seg {v : Config n} (hp : ∀ i, 0 < (z i).2) {ε : ℝ} (he : 0 < ε)
    (H : ∀ t ∈ Set.Icc (0 : ℝ) ε, Feasible (z + t • v)) : Cone z v := by
  constructor
  · intro i j h
    by_contra hc
    push Not at hc
    have R : 0 < (z i).2 + (z j).2 := add_pos (hp i) (hp j)
    set A := dotp ((v i).1 - (v j).1) ((v i).1 - (v j).1) with hA
    have A0 : 0 ≤ A := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    set η := ((z i).2 + (z j).2) * ((v i).2 + (v j).2) - dotp ((z i).1 - (z j).1) ((v i).1 - (v j).1)
      with hη
    have η0 : 0 < η := by linarith
    obtain ⟨t, t0, t1, t2⟩ : ∃ t, 0 < t ∧ t ≤ ε ∧ t * (A + 1) ≤ η := by
      refine ⟨min ε (η / (A + 1)), lt_min he (by positivity), min_le_left _ _, ?_⟩
      have := min_le_right ε (η / (A + 1))
      rwa [le_div_iff₀ (by linarith)] at this
    have g := (H t ⟨t0.le, t1⟩).apart i j h.1
    have e := dist_mv z v t i j
    rw [mv_r, mv_r] at g
    rw [h.2] at e
    set d := dist ((z + t • v) i).1 ((z + t • v) j).1
    have q : 2 * ((z i).2 + (z j).2) * d ≤ d ^ 2 + ((z i).2 + (z j).2) ^ 2 := by
      nlinarith [sq_nonneg (d - ((z i).2 + (z j).2))]
    have q2 := mul_le_mul_of_nonneg_left g R.le
    have q3 : 2 * t * η ≤ t * (t * A) := by rw [hη]; nlinarith
    have q4 : 2 * η ≤ t * A := by nlinarith
    nlinarith
  · rintro i ⟨k, b⟩ h
    have hF := H ε ⟨he.le, le_rfl⟩
    unfold Touch at h
    cases b
    · have := hF.low i k
      rw [mv_r, mv_c] at this
      simp only [Bool.false_eq_true, ite_false] at h ⊢
      rw [h] at this
      exact le_of_mul_le_mul_left (by linarith) he
    · have := hF.high i k
      rw [mv_r, mv_c] at this
      simp only [ite_true] at h ⊢
      rw [h] at this
      exact le_of_mul_le_mul_left (by linarith) he

theorem exists_crit (h : (Optimal n).Infinite) : ∃ z : Config n, Crit z := by
  classical
  obtain ⟨z₀, hz₀⟩ : ∃ z : Config n, Seg z := (infinite_optimal_iff n).1 h
  have hex : ∃ m, ∃ z : Config n, Seg z ∧ contacts z = m := ⟨_, z₀, hz₀, rfl⟩
  obtain ⟨z, hs, hm⟩ := Nat.find_spec hex
  have hmin : ∀ z' : Config n, Seg z' → contacts z ≤ contacts z' := fun z' h' => by
    rw [hm]; exact Nat.find_min' hex ⟨z', h', rfl⟩
  have hz := hs.opt
  have hp := radius_pos hz
  have K : ∀ w, Cone z w → total w = 0 → Keep z w := by
    intro w hw h0
    obtain ⟨t, ⟨h1, h2⟩, t0⟩ := ((persist hz hp hmin hw h0).and
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
    have t0 : 0 < t := t0
    refine ⟨fun i j hij => le_antisymm (hw.1 i j hij) ?_, ?_⟩
    · have R : 0 < (z i).2 + (z j).2 := add_pos (hp i) (hp j)
      have g := dist_mv_ge (w := w) (t := t) R hij
      rw [(h1 i j hij).2, mv_r, mv_r] at g
      refine le_of_mul_le_mul_left ?_ t0
      linarith
    · rintro i ⟨k, b⟩ hs
      have := h2 i _ hs
      unfold Touch at this hs
      rw [mv_r, mv_c] at this
      cases b
      · simp only [Bool.false_eq_true, ite_false] at this hs ⊢
        exact mul_left_cancel₀ t0.ne' (by linarith)
      · simp only [ite_true] at this hs ⊢
        exact mul_left_cancel₀ t0.ne' (by linarith)
  refine ⟨z, hz, K, ?_, ?_⟩
  · intro w hw i j hij
    have e1 := persist hz hp hmin hw.cone (hw.total hz hp)
    have e2 := persist hz hp hmin hw.neg.cone (hw.neg.total hz hp)
    obtain ⟨t, ⟨h1, h2⟩, t0⟩ := ((e1.and e2).and
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
    have R : 0 < (z i).2 + (z j).2 := add_pos (hp i) (hp j)
    refine parallel_of_contact (t := t) R t0 ?_ ?_ ?_
    · rw [← dist_eq_norm]; exact hij.2
    · have := (h1.1 i j hij).2
      rw [dist_eq_norm, mv_r, mv_r] at this
      have e : (z i).1 - (z j).1 + t • ((w i).1 - (w j).1)
          = ((z + t • w) i).1 - ((z + t • w) j).1 := by
        simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst]; module
      rw [e, this]; ring
    · have := (h2.1 i j hij).2
      rw [dist_eq_norm, mv_r, mv_r] at this
      have e : (z i).1 - (z j).1 - t • ((w i).1 - (w j).1)
          = ((z + t • -w) i).1 - ((z + t • -w) j).1 := by
        simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, Pi.neg_apply,
          Prod.fst_neg]
        module
      rw [e, this]; simp only [Pi.neg_apply, Prod.snd_neg]; ring
  · obtain ⟨v, hv, ε, he, H⟩ := hs
    have e : total v = 0 := by
      have h1 := H ε ⟨he.le, le_rfl⟩
      have a := hz.2 _ h1.1; have b := h1.2 _ hz.1
      rw [mv_total] at a b
      have : ε * total v = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left he.ne'
    exact ⟨v, hv, K v (cone_of_seg hp he fun t ht => (H t ht).1) e⟩

end Disks
