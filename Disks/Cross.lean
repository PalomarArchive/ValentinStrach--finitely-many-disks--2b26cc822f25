/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Disks.Hull

/-! # Two paths of edges joining opposite sides meet -/

@[expose] public section


open Finset

set_option linter.unusedSectionVars false

namespace Disks.Lift

variable {V : Type*} [Fintype V] [DecidableEq V] {D : Lift V}

/-- The edge `p q` passes strictly below the vertex `u`. -/
def Ov (D : Lift V) (p q u : V) : Prop :=
  (D.x p < D.x u ∧ D.x u < D.x q ∧ 0 < D.area p q u) ∨
  (D.x q < D.x u ∧ D.x u < D.x p ∧ 0 < D.area q p u)

/-- The edge `u v` passes strictly above the vertex `p`. -/
def Un (D : Lift V) (u v p : V) : Prop :=
  (D.x u < D.x p ∧ D.x p < D.x v ∧ D.area u v p < 0) ∨
  (D.x v < D.x p ∧ D.x p < D.x u ∧ D.area v u p < 0)

theorem Ov_symm (p q u : V) : D.Ov p q u ↔ D.Ov q p u := by unfold Ov; tauto
theorem Un_symm (p q u : V) : D.Un p q u ↔ D.Un q p u := by unfold Un; tauto

/-- Along the common range of abscissas, one edge stays above the other. -/
theorem sign_const {p q u v : V} (h : D.Face {p, q}) (h' : D.Face {u, v})
    (hpu : p ≠ u) (hpv : p ≠ v) (hqu : q ≠ u) (hqv : q ≠ v)
    (h1 : D.x p < D.x q) (h2 : D.x u < D.x v) {a b : ℝ}
    (ha : D.x p ≤ a ∧ a ≤ D.x q ∧ D.x u ≤ a ∧ a ≤ D.x v)
    (hb : D.x p ≤ b ∧ b ≤ D.x q ∧ D.x u ≤ b ∧ b ≤ D.x v)
    (sa : 0 < (D.y p * (D.x q - D.x p) + (a - D.x p) * (D.y q - D.y p)) * (D.x v - D.x u)
      - (D.y u * (D.x v - D.x u) + (a - D.x u) * (D.y v - D.y u)) * (D.x q - D.x p)) :
    0 < (D.y p * (D.x q - D.x p) + (b - D.x p) * (D.y q - D.y p)) * (D.x v - D.x u)
      - (D.y u * (D.x v - D.x u) + (b - D.x u) * (D.y v - D.y u)) * (D.x q - D.x p) := by
  let f : ℝ → ℝ := fun t =>
    (D.y p * (D.x q - D.x p) + (t - D.x p) * (D.y q - D.y p)) * (D.x v - D.x u)
      - (D.y u * (D.x v - D.x u) + (t - D.x u) * (D.y v - D.y u)) * (D.x q - D.x p)
  have hf : Continuous f := by fun_prop
  by_contra hc
  push Not at hc
  obtain ⟨c, hc', hc0⟩ : (0 : ℝ) ∈ f '' Set.uIcc b a :=
    intermediate_value_uIcc hf.continuousOn (Set.mem_uIcc.2 (Or.inl ⟨hc, sa.le⟩))
  have w1 : 0 < D.x q - D.x p := by linarith
  have w2 : 0 < D.x v - D.x u := by linarith
  have r : D.x p ≤ c ∧ c ≤ D.x q ∧ D.x u ≤ c ∧ c ≤ D.x v := by
    rcases Set.mem_uIcc.1 hc' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨by linarith [hb.1], by linarith [ha.2.1], by linarith [hb.2.2.1], by linarith [ha.2.2.2]⟩
    · exact ⟨by linarith [ha.1], by linarith [hb.2.1], by linarith [ha.2.2.1], by linarith [hb.2.2.2]⟩
  refine no_cross h h' hpu hpv hqu hqv (s := (c - D.x p) / (D.x q - D.x p))
    (t := (c - D.x u) / (D.x v - D.x u)) (div_nonneg (by linarith [r.1]) w1.le)
    ((div_le_one w1).2 (by linarith [r.2.1])) (div_nonneg (by linarith [r.2.2.1]) w2.le)
    ((div_le_one w2).2 (by linarith [r.2.2.2])) ?_ ?_
  · field_simp; ring
  · have hc0 : f c = 0 := hc0
    simp only [f] at hc0
    field_simp
    linear_combination hc0

theorem order_aux {p q u v : ℝ} {P : ℝ → Prop} (h1 : p < q) (h2 : u < v) (npu : p ≠ u)
    (npv : p ≠ v) (nqu : q ≠ u) (nqv : q ≠ v)
    (T : ∀ a b, (u ≤ a ∧ a ≤ v ∧ p ≤ a ∧ a ≤ q) → (u ≤ b ∧ b ≤ v ∧ p ≤ b ∧ b ≤ q) → (P a ↔ P b)) :
    (((p < u ∧ u < q ∧ P u) ↔ (p < v ∧ v < q ∧ P v)) ↔
      ((u < p ∧ p < v ∧ P p) ↔ (u < q ∧ q < v ∧ P q))) := by
  rcases lt_or_gt_of_ne npu with a1 | a1 <;> rcases lt_or_gt_of_ne nqv with a2 | a2
  · have b1 := a1.not_gt; have b2 := a2.not_gt; have a4 : p < v := by linarith
    simp only [a1, a2, a4, b1, b2, true_and, false_and, and_false, false_iff]
    rcases lt_or_gt_of_ne nqu with a3 | a3
    · simp [a3, a3.not_gt]
    · rw [T u q ⟨le_rfl, h2.le, a1.le, a3.le⟩ ⟨a3.le, a2.le, h1.le, le_rfl⟩]
      simp [a3]
  · have b1 := a1.not_gt; have b2 := a2.not_gt; have a4 : p < v := by linarith
    have a3 : u < q := by linarith
    simp only [a1, a2, a3, a4, b1, b2, true_and, false_and, and_false, iff_true]
    exact T u v ⟨le_rfl, h2.le, a1.le, a3.le⟩ ⟨h2.le, le_rfl, a4.le, a2.le⟩
  · have b1 := a1.not_gt; have b2 := a2.not_gt; have a3 : u < q := by linarith
    have a4 : p < v := by linarith
    simp only [a1, a2, a3, a4, b1, b2, true_and, false_and, and_false, true_iff]
    exact T p q ⟨a1.le, a4.le, le_rfl, h1.le⟩ ⟨a3.le, a2.le, h1.le, le_rfl⟩
  · have b1 := a1.not_gt; have b2 := a2.not_gt; have a3 : u < q := by linarith
    simp only [a1, a2, a3, b1, b2, true_and, false_and, and_false, false_iff]
    rcases lt_or_gt_of_ne npv with a4 | a4
    · rw [T v p ⟨h2.le, le_rfl, a4.le, a2.le⟩ ⟨a1.le, a4.le, le_rfl, h1.le⟩]
      simp [a4]
    · simp [a4, a4.not_gt]

theorem parity_aux (hG : D.Generic) {p q u v : V} (h : D.Face {p, q}) (h' : D.Face {u, v})
    (hpu : p ≠ u) (hpv : p ≠ v) (hqu : q ≠ u) (hqv : q ≠ v)
    (h1 : D.x p < D.x q) (h2 : D.x u < D.x v) :
    ((D.Ov p q u ↔ D.Ov p q v) ↔ (D.Un u v p ↔ D.Un u v q)) := by
  have npu : D.x p ≠ D.x u := fun h => hpu (hG.x_inj h)
  have npv : D.x p ≠ D.x v := fun h => hpv (hG.x_inj h)
  have nqu : D.x q ≠ D.x u := fun h => hqu (hG.x_inj h)
  have nqv : D.x q ≠ D.x v := fun h => hqv (hG.x_inj h)
  have w1 : 0 < D.x q - D.x p := by linarith
  have w2 : 0 < D.x v - D.x u := by linarith
  have S := fun a b ha hb => sign_const (a := a) (b := b) h' h hpu.symm hqu.symm hpv.symm hqv.symm
    h2 h1 ha hb
  -- signs at the four vertices, as values of one function
  let F : ℝ → ℝ := fun t =>
    (D.y u * (D.x v - D.x u) + (t - D.x u) * (D.y v - D.y u)) * (D.x q - D.x p)
      - (D.y p * (D.x q - D.x p) + (t - D.x p) * (D.y q - D.y p)) * (D.x v - D.x u)
  have e1 : (0 < D.area p q u) ↔ 0 < F (D.x u) := by
    have : F (D.x u) = D.area p q u * (D.x v - D.x u) := by simp only [F, area]; ring
    rw [this, mul_pos_iff_of_pos_right w2]
  have e2 : (0 < D.area p q v) ↔ 0 < F (D.x v) := by
    have : F (D.x v) = D.area p q v * (D.x v - D.x u) := by simp only [F, area]; ring
    rw [this, mul_pos_iff_of_pos_right w2]
  have e3 : (D.area u v p < 0) ↔ 0 < F (D.x p) := by
    have : F (D.x p) = (- D.area u v p) * (D.x q - D.x p) := by simp only [F, area]; ring
    rw [this, mul_pos_iff_of_pos_right w1, neg_pos]
  have e4 : (D.area u v q < 0) ↔ 0 < F (D.x q) := by
    have : F (D.x q) = (- D.area u v q) * (D.x q - D.x p) := by simp only [F, area]; ring
    rw [this, mul_pos_iff_of_pos_right w1, neg_pos]
  have n1 : ¬ D.x q < D.x p := by linarith
  have n2 : ¬ D.x v < D.x u := by linarith
  have o1 : D.Ov p q u ↔ D.x p < D.x u ∧ D.x u < D.x q ∧ 0 < F (D.x u) := by
    rw [← e1]; unfold Ov
    exact or_iff_left fun h => by linarith [h.1, h.2.1]
  have o2 : D.Ov p q v ↔ D.x p < D.x v ∧ D.x v < D.x q ∧ 0 < F (D.x v) := by
    rw [← e2]; unfold Ov
    exact or_iff_left fun h => by linarith [h.1, h.2.1]
  have o3 : D.Un u v p ↔ D.x u < D.x p ∧ D.x p < D.x v ∧ 0 < F (D.x p) := by
    rw [← e3]; unfold Un
    exact or_iff_left fun h => by linarith [h.1, h.2.1]
  have o4 : D.Un u v q ↔ D.x u < D.x q ∧ D.x q < D.x v ∧ 0 < F (D.x q) := by
    rw [← e4]; unfold Un
    exact or_iff_left fun h => by linarith [h.1, h.2.1]
  rw [o1, o2, o3, o4]
  have T : ∀ a b, (D.x u ≤ a ∧ a ≤ D.x v ∧ D.x p ≤ a ∧ a ≤ D.x q) →
      (D.x u ≤ b ∧ b ≤ D.x v ∧ D.x p ≤ b ∧ b ≤ D.x q) → (0 < F a ↔ 0 < F b) :=
    fun a b ha hb => ⟨S a b ha hb, S b a hb ha⟩
  exact order_aux (P := fun t => 0 < F t) h1 h2 npu npv nqu nqv T

theorem iff_aux1 {A B C E : Prop} (h : (A ↔ B) ↔ (C ↔ E)) : (B ↔ A) ↔ (C ↔ E) := by
  rw [iff_comm (a := B)]; exact h
theorem iff_aux2 {A B C E : Prop} (h : (A ↔ B) ↔ (C ↔ E)) : (A ↔ B) ↔ (E ↔ C) := by
  rw [iff_comm (a := E)]; exact h

theorem parity (hG : D.Generic) {p q u v : V} (h : D.Face {p, q}) (h' : D.Face {u, v})
    (hpq : p ≠ q) (huv : u ≠ v) (hpu : p ≠ u) (hpv : p ≠ v) (hqu : q ≠ u) (hqv : q ≠ v) :
    ((D.Ov p q u ↔ D.Ov p q v) ↔ (D.Un u v p ↔ D.Un u v q)) := by
  have n1 : D.x p ≠ D.x q := fun h => hpq (hG.x_inj h)
  have n2 : D.x u ≠ D.x v := fun h => huv (hG.x_inj h)
  have c1 : ({q, p} : Finset V) = {p, q} := pair_comm _ _
  have c2 : ({v, u} : Finset V) = {u, v} := pair_comm _ _
  rcases lt_or_gt_of_ne n1 with a1 | a1 <;> rcases lt_or_gt_of_ne n2 with a2 | a2
  · exact parity_aux hG h h' hpu hpv hqu hqv a1 a2
  · have := parity_aux hG h (c2 ▸ h') hpv hpu hqv hqu a1 a2
    rw [Un_symm v u p, Un_symm v u q] at this; exact iff_aux1 this
  · have := parity_aux hG (c1 ▸ h) h' hqu hqv hpu hpv a1 a2
    rw [Ov_symm q p u, Ov_symm q p v] at this; exact iff_aux2 this
  · have := parity_aux hG (c1 ▸ h) (c2 ▸ h') hqv hqu hpv hpu a1 a2
    rw [Un_symm v u p, Un_symm v u q, Ov_symm q p u, Ov_symm q p v] at this; exact iff_aux1 (iff_aux2 this)

open Classical in
/-- Parity of the number of edges of a walk passing below `u`. -/
noncomputable def par (D : Lift V) {G : SimpleGraph V} : {a b : V} → G.Walk a b → V → Bool
  | _, _, .nil, _ => false
  | a, _, .cons (v := c) _ w, u => xor (decide (D.Ov a c u)) (par D w u)

open Classical in
theorem par_edge (hG : D.Generic) {G : SimpleGraph V} (hE : ∀ p q, G.Adj p q → D.Face {p, q})
    {u v : V} (huv : G.Adj u v) {a b : V} (w : G.Walk a b) (hu : u ∉ w.support)
    (hv : v ∉ w.support) : xor (D.par w u) (D.par w v) = xor (decide (D.Un u v a)) (decide (D.Un u v b)) := by
  induction w with
  | nil => simp [par]
  | @cons a c b h w ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hu hv
    have hc : c ∈ w.support := w.start_mem_support
    have := parity hG (hE _ _ h) (hE _ _ huv) h.ne huv.ne (Ne.symm hu.1) (Ne.symm hv.1)
      (fun e => hu.2 (e ▸ hc)) (fun e => hv.2 (e ▸ hc))
    have ih := ih hu.2 hv.2
    simp only [par]
    by_cases i1 : D.Ov a c u <;> by_cases i2 : D.Ov a c v <;> by_cases i3 : D.Un u v a <;>
      by_cases i4 : D.Un u v c <;> simp only [i1, i2, i3, i4] at this ih ⊢ <;>
      first
      | (exfalso; tauto)
      | (revert ih; cases D.par w u <;> cases D.par w v <;> cases decide (D.Un u v b) <;> simp)

open Classical in
theorem par_top (hG : D.Generic) {G : SimpleGraph V} {t : V} (ht : ∀ v, v ≠ t → D.y v < D.y t)
    {a b : V} (w : G.Walk a b) (h : t ∉ w.support) :
    D.par w t = xor (decide (D.x a < D.x t)) (decide (D.x b < D.x t)) := by
  induction w with
  | nil => simp [par]
  | @cons a c b h' w ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at h
    have hc : t ≠ c := fun e => h.2 (e ▸ w.start_mem_support)
    have ya := ht a (Ne.symm h.1); have yc := ht c hc.symm
    have na : D.x a ≠ D.x t := fun e => h.1 (hG.x_inj e).symm
    have nc : D.x c ≠ D.x t := fun e => hc (hG.x_inj e).symm
    have key : ∀ p q, D.y p < D.y t → D.y q < D.y t → D.x p < D.x t → D.x t < D.x q →
        0 < D.area p q t := by
      intro p q h1 h2 h3 h4; unfold area
      nlinarith [mul_pos (sub_pos.2 h3) (sub_pos.2 h2), mul_pos (sub_pos.2 h4) (sub_pos.2 h1)]
    have : D.Ov a c t ↔ (¬ (D.x a < D.x t ↔ D.x c < D.x t)) := by
      unfold Ov
      rcases lt_or_gt_of_ne na with h1 | h1 <;> rcases lt_or_gt_of_ne nc with h2 | h2
      · simp [h1, h2, h1.not_gt, h2.not_gt]
      · simp [h1, h2, h1.not_gt, h2.not_gt, key a c ya yc h1 h2]
      · simp [h1, h2, h1.not_gt, h2.not_gt, key c a yc ya h2 h1]
      · simp [h1, h2, h1.not_gt, h2.not_gt]
    simp only [par, ih h.2, this]
    by_cases i1 : D.x a < D.x t <;> by_cases i2 : D.x c < D.x t <;> by_cases i3 : D.x b < D.x t <;>
      simp [i1, i2, i3]

theorem par_bot {G : SimpleGraph V} {t : V} (ht : ∀ v, v ≠ t → D.y t < D.y v)
    {a b : V} (w : G.Walk a b) (h : t ∉ w.support) : D.par w t = false := by
  induction w with
  | nil => simp [par]
  | @cons a c b h' w ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at h
    have hc : t ≠ c := fun e => h.2 (e ▸ w.start_mem_support)
    have ya := ht a (Ne.symm h.1); have yc := ht c hc.symm
    have key : ∀ p q, D.y t < D.y p → D.y t < D.y q → D.x p < D.x t → D.x t < D.x q →
        ¬ 0 < D.area p q t := by
      intro p q h1 h2 h3 h4; unfold area
      nlinarith [mul_pos (sub_pos.2 h3) (sub_pos.2 h2), mul_pos (sub_pos.2 h4) (sub_pos.2 h1)]
    have : ¬ D.Ov a c t := by
      rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact key a c ya yc h1 h2 h3
      · exact key c a yc ya h1 h2 h3
    simp [par, ih h.2, this]

/-- A path of edges from the left to the right vertex meets every path from the lowest to the
highest vertex. -/
theorem walks_meet (hG : D.Generic) {G : SimpleGraph V} (hE : ∀ p q, G.Adj p q → D.Face {p, q})
    {L R T B : V} (hL : ∀ v, v ≠ L → D.x L < D.x v) (hR : ∀ v, v ≠ R → D.x v < D.x R)
    (hT : ∀ v, v ≠ T → D.y v < D.y T) (hB : ∀ v, v ≠ B → D.y B < D.y v)
    (w : G.Walk L R) (w' : G.Walk B T) : ∃ v, v ∈ w.support ∧ v ∈ w'.support := by
  classical
  by_contra hno
  push Not at hno
  have const : ∀ {a b : V} (w' : G.Walk a b), (∀ v ∈ w'.support, v ∉ w.support) →
      D.par w a = D.par w b := by
    intro a b w' h
    induction w' with
    | nil => rfl
    | @cons a c b h' w' ih =>
      rw [← ih fun v hv => h v (by simp [hv])]
      have e := par_edge hG hE h' w (h a (by simp)) (h c (by simp))
      have x1 : ¬ D.Un a c L := by
        rintro (⟨h1, -⟩ | ⟨h1, -⟩)
        · exact absurd h1 (not_lt.2 (by by_cases h : a = L; · rw [h]
                                        · exact (hL a h).le))
        · exact absurd h1 (not_lt.2 (by by_cases h : c = L; · rw [h]
                                        · exact (hL c h).le))
      have x2 : ¬ D.Un a c R := by
        rintro (⟨-, h1, -⟩ | ⟨-, h1, -⟩)
        · exact absurd h1 (not_lt.2 (by by_cases h : c = R; · rw [h]
                                        · exact (hR c h).le))
        · exact absurd h1 (not_lt.2 (by by_cases h : a = R; · rw [h]
                                        · exact (hR a h).le))
      simp only [x1, x2, decide_false, Bool.xor_false] at e
      revert e; cases D.par w a <;> cases D.par w c <;> simp
  have hd : ∀ v ∈ w'.support, v ∉ w.support := fun v hv h => hno v h hv
  have e := const w' hd
  have hBw := hd B w'.start_mem_support
  have hTw := hd T w'.end_mem_support
  have hTL : L ≠ T := fun h => hTw (h ▸ w.start_mem_support)
  have hTR : R ≠ T := fun h => hTw (h ▸ w.end_mem_support)
  rw [par_bot hB w hBw, par_top hG hT w hTw] at e
  simp [hL T hTL.symm, (hR T hTR.symm).not_gt] at e

end Disks.Lift
