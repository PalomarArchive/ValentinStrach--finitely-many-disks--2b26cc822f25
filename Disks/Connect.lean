/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Disks.Motion

/-!
# The contact graph of the discs is connected
-/

@[expose] public section


open Finset

set_option linter.unusedSectionVars false

namespace Disks

variable {n : ℕ} {z : Config n}

theorem fin_two_third : ∀ {k l k' : Fin 2}, l ≠ k → k' ≠ l → k' = k := by decide

/-- Contacts between discs. -/
def TG (z : Config n) : SimpleGraph (Fin n) where
  Adj := Tan z
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open Classical in
/-- Translate some of the discs along an axis. -/
noncomputable def lft (P : Fin n → Prop) (k : Fin 2) (c : ℝ) : Config n := fun j =>
  if P j then (EuclideanSpace.single k c, 0) else 0

theorem lft_r (P : Fin n → Prop) (k : Fin 2) (c : ℝ) (j : Fin n) : (lft P k c j).2 = 0 := by
  unfold lft; split_ifs <;> rfl
theorem lft_pos {P : Fin n → Prop} {k : Fin 2} {c : ℝ} {j : Fin n} (h : P j) (l : Fin 2) :
    (lft P k c j).1 l = if l = k then c else 0 := by
  unfold lft; rw [if_pos h]; simp [Pi.single_apply]
theorem lft_neg {P : Fin n → Prop} {k : Fin 2} {c : ℝ} {j : Fin n} (h : ¬ P j) (l : Fin 2) :
    (lft P k c j).1 l = 0 := by
  unfold lft; rw [if_neg h]; simp
theorem lft_total (P : Fin n → Prop) (k : Fin 2) (c : ℝ) : total (lft P k c) = 0 := by
  unfold total; exact sum_eq_zero fun j _ => lft_r P k c j

theorem lft_dotp (P : Fin n → Prop) (k : Fin 2) (c : ℝ) (i j : Fin n) :
    dotp ((z i).1 - (z j).1) ((lft P k c i).1 - (lft P k c j).1)
      = ((z i).1 k - (z j).1 k) * ((lft P k c i).1 k - (lft P k c j).1 k) := by
  simp only [dotp, PiLp.sub_apply]
  have h : ∀ l, l ≠ k → ∀ j, (lft P k c j).1 l = 0 := fun l hl j => by
    by_cases hj : P j
    · rw [lft_pos hj, if_neg hl]
    · rw [lft_neg hj]
  fin_cases k
  · have h1 : ∀ j, (lft P 0 c j).1 1 = 0 := h 1 (by decide)
    simp [h1]
  · have h1 : ∀ j, (lft P 1 c j).1 0 = 0 := h 0 (by decide)
    simp [h1]

/-- The direction of a side. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem lft_cone {P : Fin n → Prop} {k : Fin 2} {b : Bool}
    (h1 : ∀ i j, Tan z i j → P i → ¬ P j → 0 ≤ sgn b * ((z i).1 k - (z j).1 k))
    (h2 : ∀ i, P i → ¬ Touch z i (k, b)) : Cone z (lft P k (sgn b)) := by
  constructor
  · intro i j h
    rw [lft_dotp, lft_r, lft_r, add_zero, mul_zero]
    by_cases hi : P i <;> by_cases hj : P j
    · rw [lft_pos hi, lft_pos hj]; simp
    · rw [lft_pos hi, lft_neg hj]; simp only [ite_true, sub_zero]
      have := h1 i j h hi hj; linarith
    · rw [lft_neg hi, lft_pos hj]; simp only [ite_true]
      have := h1 j i h.symm hj hi; linarith
    · rw [lft_neg hi, lft_neg hj]; simp
  · rintro i ⟨l, c⟩ h
    rw [lft_r]
    by_cases hi : P i
    · rw [lft_pos hi]
      by_cases hl : l = k
      · subst hl
        have : c ≠ b := fun e => h2 i hi (e ▸ h)
        cases b <;> cases c <;> simp_all [sgn]
      · simp [hl]
    · rw [lft_neg hi]; simp

/-- Every component touches every side. -/
theorem touches (hC : Crit z) (hp : ∀ i, 0 < (z i).2) (i : Fin n) (s : Side) :
    ∃ j, (TG z).Reachable i j ∧ Touch z j s := by
  classical
  obtain ⟨k, b⟩ := s
  by_contra hno
  push Not at hno
  obtain ⟨m, hm, hmax⟩ := (univ.filter fun j => (TG z).Reachable i j).exists_max_image
    (fun j => sgn b * (z j).1 k) ⟨i, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hm hmax
  have hs : sgn b ≠ 0 := by cases b <;> simp [sgn]
  -- lift all the highest discs
  have flat : ∀ x j, (TG z).Reachable i x → sgn b * (z x).1 k = sgn b * (z m).1 k → Tan z x j →
      (z j).1 k = (z x).1 k := by
    intro x j hx hxm hxj
    let P : Fin n → Prop := fun j => (TG z).Reachable i j ∧ sgn b * (z j).1 k = sgn b * (z m).1 k
    have hw := hC.keep (lft P k (sgn b)) (lft_cone (P := P) (fun u v huv hu _ => by
        have hv : (TG z).Reachable i v := hu.1.trans (SimpleGraph.Adj.reachable huv)
        have := hmax v hv
        have := hu.2
        linarith) fun u hu => hno u hu.1) (lft_total _ _ _)
    have hj : (TG z).Reachable i j := hx.trans (SimpleGraph.Adj.reachable hxj)
    have hPx : P x := ⟨hx, hxm⟩
    by_cases hPj : P j
    · exact mul_left_cancel₀ hs (hPj.2.trans hxm.symm)
    · have := hw.1 x j hxj
      rw [lft_dotp, lft_r, lft_r, lft_pos hPx, lft_neg hPj] at this
      simp only [ite_true, add_zero, mul_zero, sub_zero] at this
      have := (mul_eq_zero.1 this.symm).resolve_right hs
      linarith
  -- lift one of them
  have hw := hC.keep (lft (fun j => j = m) k (sgn b)) (lft_cone (fun u v huv hu _ => by
    subst hu; rw [flat u v hm rfl huv]; simp) fun u hu => hu ▸ hno m hm) (lft_total _ _ _)
  have free : ∀ j, ¬ Tan z m j := by
    intro j hj
    have := congrArg (fun p : Plane => p k) (hC.par _ hw m j hj)
    simp only [lft_r, add_zero, zero_div, zero_smul, PiLp.sub_apply, PiLp.zero_apply] at this
    rw [lft_pos (P := fun j => j = m) rfl, lft_neg (P := fun j => j = m) hj.1.symm] at this
    simp [hs] at this
  -- a single disc can be enlarged
  obtain ⟨l, hl⟩ : ∃ l : Fin 2, l ≠ k := by
    fin_cases k
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  have notk : ∀ c, ¬ Touch z m (k, c) := by
    intro c hc
    have := hw.2 m _ hc
    rw [lft_r, lft_pos (P := fun j => j = m) rfl] at this
    cases c <;> simp at this <;> first | exact hs this | exact hs this.symm
  have big : ∀ c : Bool, ¬ Touch z m (l, c) → False := by
    intro c hc
    let w : Config n := fun j => if j = m then (EuclideanSpace.single l (sgn c), 1) else 0
    have wm : w m = (EuclideanSpace.single l (sgn c), 1) := if_pos rfl
    have wo : ∀ j, j ≠ m → w j = 0 := fun j hj => if_neg hj
    have hcone : Cone z w := by
      constructor
      · intro u v huv
        have hu : u ≠ m := by rintro rfl; exact free _ huv
        have hv : v ≠ m := by rintro rfl; exact free _ huv.symm
        rw [wo u hu, wo v hv]; simp [dotp]
      · rintro u ⟨k', c'⟩ hu
        by_cases hum : u = m
        · subst hum
          have hk' : k' = l := by
            by_contra h
            have : k' = k := fin_two_third hl h
            exact notk c' (this ▸ hu)
          subst hk'
          have : c' ≠ c := fun e => hc (e ▸ hu)
          rw [wm]
          cases c <;> cases c' <;> simp_all [sgn]
        · rw [wo u hum]; simp
    have h1 := total_nonpos hC.opt hp hcone
    have : total w = 1 := by
      unfold total
      rw [sum_eq_single m (fun j _ hj => by rw [wo j hj]; rfl) (by simp), wm]
    linarith
  have t0 : Touch z m (l, false) := by by_contra h; exact big _ h
  have t1 : Touch z m (l, true) := by by_contra h; exact big _ h
  simp only [Touch, Bool.false_eq_true, ite_false, ite_true] at t0 t1
  have a := hC.opt.1.low m k; have b' := hC.opt.1.high m k
  refine notk b ?_
  cases b <;> simp only [Touch, Bool.false_eq_true, ite_false, ite_true] <;> linarith

theorem side_walk {i a b : Fin n} {s t : Side} (ha : (TG z).Reachable i a)
    (hb : (TG z).Reachable i b) (hs : Touch z a s) (ht : Touch z b t) :
    ∃ w : (CG z).Walk (.inr s) (.inr t), ∀ v ∈ w.support, v = .inr s ∨ v = .inr t ∨
      ∃ x, v = .inl x ∧ (TG z).Reachable i x := by
  classical
  obtain ⟨p⟩ := ha.symm.trans hb
  let φ : TG z →g CG z := ⟨Sum.inl, fun h => h⟩
  have h1 : (CG z).Adj (.inr s) (φ a) := hs
  have h2 : (CG z).Adj (φ b) (.inr t) := ht
  refine ⟨.cons h1 ((p.map φ).concat h2), fun v hv => ?_⟩
  rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat,
    SimpleGraph.Walk.support_map] at hv
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
    or_false] at hv
  rcases hv with h | ⟨x, hx, rfl⟩ | h
  · exact .inl h
  · exact .inr (.inr ⟨x, rfl, ha.trans ⟨p.takeUntil x hx⟩⟩)
  · exact .inr (.inl h)

/-- **The contact graph is connected.** -/
theorem tan_connected (hC : Crit z) (i j : Fin n) : (TG z).Reachable i j := by
  have hp := radius_pos hC.opt
  obtain ⟨D, hD, hG⟩ := exists_good_generic hC.opt.1 hp
  have P := hD.placed
  obtain ⟨a, ha, ta⟩ := touches hC hp i (0, false)
  obtain ⟨b, hb, tb⟩ := touches hC hp i (0, true)
  obtain ⟨c, hc, tc⟩ := touches hC hp j (1, false)
  obtain ⟨d, hd, td⟩ := touches hC hp j (1, true)
  obtain ⟨w, hw⟩ := side_walk ha hb ta tb
  obtain ⟨w', hw'⟩ := side_walk hc hd tc td
  obtain ⟨v, h1, h2⟩ := Lift.walks_meet hG hD.edge P.xL P.xR P.yT P.yB w w'
  rcases hw v h1 with rfl | rfl | ⟨x, rfl, hx⟩
  · rcases hw' _ h2 with h | h | ⟨x, h, -⟩ <;> simp at h
  · rcases hw' _ h2 with h | h | ⟨x, h, -⟩ <;> simp at h
  · rcases hw' _ h2 with h | h | ⟨y, h, hy⟩
    · simp at h
    · simp at h
    · cases h; exact hx.trans hy.symm

end Disks
