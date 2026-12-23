/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Disks.Drawing
public import Disks.Turn

/-!
# Counting edges, triangles and faces which are not made of contacts

Directed edges are used throughout: every directed edge except the four outer ones has one
triangle on its left.
-/

@[expose] public section


open Finset

set_option linter.unusedSectionVars false

namespace Disks

namespace Lift

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Lift V)

/-- `p q r` is a face and `r` is on the left of `p q`. -/
def Lf (p q r : V) : Prop := 0 < D.area p q r ∧ D.Face {p, q, r}

variable {D}

theorem Lf.ne {p q r : V} (h : D.Lf p q r) : p ≠ q ∧ q ≠ r ∧ r ≠ p := by
  have h := h.1
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> unfold area at h <;> ring_nf at h <;> exact lt_irrefl _ h

theorem Lf.rot {p q r : V} (h : D.Lf p q r) : D.Lf q r p :=
  ⟨by rw [area_rot]; exact h.1, by
    have : ({q, r, p} : Finset V) = {p, q, r} := by ext; simp; tauto
    rw [this]; exact h.2⟩

theorem Lf.edge {p q r : V} (h : D.Lf p q r) : D.Face {q, r} := face_edge h.2 h.rot.1.ne'

theorem Lf.unique {p q r r' : V} (h : D.Lf p q r) (h' : D.Lf p q r') : r = r' :=
  left_unique h.2 h'.2 h.1 h'.1

open Classical in
/-- The vertex on the left of an edge. -/
noncomputable def nx (D : Lift V) (e : V × V) : V :=
  if h : ∃ r, D.Lf e.1 e.2 r then h.choose else e.1

theorem Lf.nx {p q r : V} (h : D.Lf p q r) : D.nx (p, q) = r := by
  have h' : ∃ r, D.Lf (p, q).1 (p, q).2 r := ⟨r, h⟩
  unfold Lift.nx
  rw [dif_pos h']
  exact h'.choose_spec.unique h

/-- The next edge of the triangle on the left. -/
noncomputable def ph (D : Lift V) (e : V × V) : V × V := (e.2, D.nx e)

theorem Lf.ph {p q r : V} (h : D.Lf p q r) : D.ph (p, q) = (q, r) := by
  unfold Lift.ph; rw [h.nx]

open Classical in
/-- Edges, with a direction. -/
noncomputable def dE (D : Lift V) : Finset (V × V) :=
  univ.filter fun e => e.1 ≠ e.2 ∧ D.Face {e.1, e.2}

open Classical in
/-- Directed edges which are not in `G`. -/
noncomputable def Ad (D : Lift V) (G : SimpleGraph V) : Finset (V × V) :=
  univ.filter fun e => e.1 ≠ e.2 ∧ D.Face {e.1, e.2} ∧ ¬ G.Adj e.1 e.2

open Classical in
/-- Directed edges of `G` whose left triangle has an edge which is not in `G`. -/
noncomputable def Bad (D : Lift V) (G : SimpleGraph V) : Finset (V × V) :=
  univ.filter fun e => G.Adj e.1 e.2 ∧ ∃ r, D.Lf e.1 e.2 r ∧ (¬ G.Adj e.2 r ∨ ¬ G.Adj r e.1)

theorem mem_Ad {G : SimpleGraph V} {p q : V} :
    (p, q) ∈ D.Ad G ↔ p ≠ q ∧ D.Face {p, q} ∧ ¬ G.Adj p q := by simp [Ad]

theorem Lf.mem_Ad {G : SimpleGraph V} {p q r : V} (h : D.Lf p q r) (hn : ¬ G.Adj p q) :
    (p, q) ∈ D.Ad G := Lift.mem_Ad.2 ⟨h.ne.1, h.rot.rot.edge, hn⟩

theorem mem_Bad {G : SimpleGraph V} {p q : V} : (p, q) ∈ D.Bad G ↔
    G.Adj p q ∧ ∃ r, D.Lf p q r ∧ (¬ G.Adj q r ∨ ¬ G.Adj r p) := by simp [Bad]

/-- A bad edge comes after an added one in its triangle. -/
theorem bad_from {G : SimpleGraph V} {e : V × V} (h : e ∈ D.Bad G) :
    ∃ a ∈ D.Ad G, D.ph a = e ∨ D.ph (D.ph a) = e := by
  obtain ⟨p, q⟩ := e
  obtain ⟨-, r, hr, h | h⟩ := mem_Bad.1 h
  · exact ⟨(q, r), hr.rot.mem_Ad h, .inr (by rw [hr.rot.ph, hr.rot.rot.ph])⟩
  · exact ⟨(r, p), hr.rot.rot.mem_Ad h, .inl hr.rot.rot.ph⟩

theorem card_bad (G : SimpleGraph V) : (D.Bad G).card ≤ 2 * (D.Ad G).card := by
  have : D.Bad G ⊆ (D.Ad G).image D.ph ∪ (D.Ad G).image (fun a => D.ph (D.ph a)) := by
    intro e he
    obtain ⟨a, ha, h | h⟩ := bad_from he
    · exact mem_union_left _ (mem_image.2 ⟨a, ha, h⟩)
    · exact mem_union_right _ (mem_image.2 ⟨a, ha, h⟩)
  have h1 := card_le_card this
  have h2 := card_union_le ((D.Ad G).image D.ph) ((D.Ad G).image (fun a => D.ph (D.ph a)))
  have h3 := card_image_le (s := D.Ad G) (f := D.ph)
  have h4 := card_image_le (s := D.Ad G) (f := fun a => D.ph (D.ph a))
  omega

/-- With four added directed edges and six bad ones, no triangle has two added edges. -/
theorem one_added {G : SimpleGraph V} (h4 : (D.Ad G).card ≤ 4) (h6 : 6 ≤ (D.Bad G).card)
    {u v w : V} (h : D.Lf u v w) (h1 : ¬ G.Adj u v) : G.Adj v w := by
  by_contra h2
  have a1 := h.mem_Ad h1
  have a2 := h.rot.mem_Ad h2
  have hne : (u, v) ≠ (v, w) := fun e => h.ne.1 (Prod.mk.inj e).1
  set A := ((D.Ad G).erase (u, v)).erase (v, w) with hA
  have cA : A.card + 2 = (D.Ad G).card := by
    have e1 := card_erase_add_one a1
    have e2 : A.card + 1 = ((D.Ad G).erase (u, v)).card :=
      card_erase_add_one (mem_erase.2 ⟨hne.symm, a2⟩)
    omega
  have : D.Bad G ⊆ insert (w, u) (A.image D.ph ∪ A.image (fun a => D.ph (D.ph a))) := by
    intro e he
    have hG : G.Adj e.1 e.2 := (mem_Bad.1 (show (e.1, e.2) ∈ D.Bad G from he)).1
    obtain ⟨a, ha, hh⟩ := bad_from he
    by_cases e1 : a = (u, v)
    · subst e1
      rw [h.ph, h.rot.ph] at hh
      rcases hh with rfl | rfl
      · exact absurd hG h2
      · exact mem_insert_self _ _
    by_cases e2 : a = (v, w)
    · subst e2
      rw [h.rot.ph, h.rot.rot.ph] at hh
      rcases hh with rfl | rfl
      · exact mem_insert_self _ _
      · exact absurd hG h1
    have hA' : a ∈ A := mem_erase.2 ⟨e2, mem_erase.2 ⟨e1, ha⟩⟩
    refine mem_insert_of_mem ?_
    rcases hh with hh | hh
    · exact mem_union_left _ (mem_image.2 ⟨a, hA', hh⟩)
    · exact mem_union_right _ (mem_image.2 ⟨a, hA', hh⟩)
  have h1 := card_le_card this
  have h0 := card_insert_le (w, u) (A.image D.ph ∪ A.image (fun a => D.ph (D.ph a)))
  have h2 := card_union_le (A.image D.ph) (A.image (fun a => D.ph (D.ph a)))
  have h3 := card_image_le (s := A) (f := D.ph)
  have h4 := card_image_le (s := A) (f := fun a => D.ph (D.ph a))
  omega

end Lift

open Lift

variable {n : ℕ} {z : Config n} {D : Lift (Vx n)}

/-- The outer edges, with the outside on their left. -/
def Outer (n : ℕ) : Finset (Vx n × Vx n) := {(sB, sL), (sR, sB), (sT, sR), (sL, sT)}

/-- A vertex which is not a corner is strictly inside. -/
theorem inside (hP : Placed z D) (hG : D.Generic) {p q v : Vx n} (hpq : p ≠ q)
    (hv : v = p ∨ v = q) (h1 : v ≠ sL) (h2 : v ≠ sB) (h3 : v ≠ sR) (h4 : v ≠ sT)
    (h : ∀ r, D.area p q r ≤ 0) : False := by
  have f0 : D.area p q v = 0 := by
    rcases hv with rfl | rfl
    · exact area_self_left _ _
    · exact area_self_right _ _
  have a1 := hP.LB v h1 h2
  have a2 := hP.BR v h2 h3
  have a3 := hP.RT v h3 h4
  have a4 := hP.TL v h4 h1
  have fL := h sL; have fR := h sR; have fB := h sB; have fT := h sT
  have key : D.area p q sL = 0 ∧ D.area p q sR = 0 := by
    rcases le_total 0 (D.area sR sL v) with s | s
    · have e : D.area sL sB sR * D.area p q v = D.area sB sR v * D.area p q sL
          + D.area sR sL v * D.area p q sB + D.area sL sB v * D.area p q sR := by
        unfold area; ring
      rw [f0, mul_zero] at e
      have m1 := mul_nonpos_of_nonneg_of_nonpos a2.le fL
      have m2 := mul_nonpos_of_nonneg_of_nonpos s fB
      have m3 := mul_nonpos_of_nonneg_of_nonpos a1.le fR
      have z1 : D.area sB sR v * D.area p q sL = 0 := by linarith
      have z2 : D.area sL sB v * D.area p q sR = 0 := by linarith
      exact ⟨(mul_eq_zero.1 z1).resolve_left a2.ne', (mul_eq_zero.1 z2).resolve_left a1.ne'⟩
    · have s' : 0 ≤ D.area sL sR v := by rw [area_swap]; linarith
      have e : D.area sR sT sL * D.area p q v = D.area sT sL v * D.area p q sR
          + D.area sL sR v * D.area p q sT + D.area sR sT v * D.area p q sL := by
        unfold area; ring
      rw [f0, mul_zero] at e
      have m1 := mul_nonpos_of_nonneg_of_nonpos a4.le fR
      have m2 := mul_nonpos_of_nonneg_of_nonpos s' fT
      have m3 := mul_nonpos_of_nonneg_of_nonpos a3.le fL
      have z1 : D.area sT sL v * D.area p q sR = 0 := by linarith
      have z2 : D.area sR sT v * D.area p q sL = 0 := by linarith
      exact ⟨(mul_eq_zero.1 z2).resolve_left a3.ne', (mul_eq_zero.1 z1).resolve_left a4.ne'⟩
  have on : ∀ r, D.area p q r = 0 → r = p ∨ r = q := by
    intro r hr
    by_contra hc
    push Not at hc
    exact hG.area_ne p q r hpq hc.1.symm hc.2.symm hr
  have hLR : (sL : Vx n) ≠ sR := by simp
  rcases on _ key.1 with e | e <;> rcases on _ key.2 with e' | e' <;> rcases hv with e'' | e''
  all_goals first
    | exact hLR (e.trans e'.symm)
    | exact h1 (e''.trans e.symm)
    | exact h3 (e''.trans e'.symm)

theorem exists_lf (hP : Placed z D) (hG : D.Generic) {p q : Vx n} (hpq : p ≠ q)
    (hf : D.Face {p, q}) (hO : (p, q) ∉ Outer n) : ∃ r, D.Lf p q r := by
  refine exists_left hG hf hpq ?_
  by_contra hc
  push Not at hc
  have cor : ∀ v : Vx n, v = p ∨ v = q → v = sL ∨ v = sB ∨ v = sR ∨ v = sT := by
    intro v hv
    by_contra h
    push Not at h
    exact inside hP hG hpq hv h.1 h.2.1 h.2.2.1 h.2.2.2 hc
  have x1 : 0 < D.area sL sB sR := hP.LB _ (by simp) (by simp)
  have x2 : 0 < D.area sB sR sT := hP.BR _ (by simp) (by simp)
  have x3 : 0 < D.area sR sT sL := hP.RT _ (by simp) (by simp)
  have x4 : 0 < D.area sT sL sB := hP.TL _ (by simp) (by simp)
  have r1 := area_rot (D := D) sL sB sR; have r1' := area_rot (D := D) sB sR sL
  have r2 := area_rot (D := D) sB sR sT; have r2' := area_rot (D := D) sR sT sB
  have r3 := area_rot (D := D) sR sT sL; have r3' := area_rot (D := D) sT sL sR
  have r4 := area_rot (D := D) sT sL sB; have r4' := area_rot (D := D) sL sB sT
  have cL := hc sL; have cR := hc sR; have cB := hc sB; have cT := hc sT
  rcases cor p (.inl rfl) with rfl | rfl | rfl | rfl <;>
    rcases cor q (.inr rfl) with rfl | rfl | rfl | rfl <;>
    first
      | exact hpq rfl
      | (apply hO; simp [Outer]; done)
      | linarith

theorem lf_disc (hP : Placed z D) (hG : D.Generic) {p q : Vx n} (hpq : p ≠ q)
    (hf : D.Face {p, q}) (h : (∃ i, p = .inl i) ∨ ∃ i, q = .inl i) : ∃ r, D.Lf p q r := by
  refine exists_lf hP hG hpq hf ?_
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [Outer]

open Classical in
theorem card_dE (hP : Placed z D) (hG : D.Generic) : D.dE.card ≤ 6 * n + 10 := by
  set E := D.dE \ Outer n with hE
  have hE' : ∀ e ∈ E, D.Lf e.1 e.2 (D.nx e) := by
    rintro ⟨p, q⟩ he
    simp only [hE, dE, mem_sdiff, mem_filter, mem_univ, true_and] at he
    obtain ⟨r, hr⟩ := exists_lf hP hG he.1.1 he.1.2 he.2
    rw [hr.nx]; exact hr
  let F : Vx n × Vx n → Finset (Vx n) := fun e => {e.1, e.2, D.nx e}
  set Fs := E.image F with hFs
  have h3 : ∀ S ∈ Fs, S.card = 3 ∧ D.Face S := by
    intro S hS
    obtain ⟨e, he, rfl⟩ := mem_image.1 hS
    have := hE' e he
    exact ⟨card_eq_three.2 ⟨_, _, _, this.ne.1, this.ne.2.2.symm, this.ne.2.1, rfl⟩, this.2⟩
  have hc := card_faces hG h3 hP.xL hP.xR hP.yT hP.yB (by simp) (by simp) (by simp) (by simp)
    (by simp)
  have hV : Fintype.card (Vx n) = n + 4 := by simp [Vx, Side]
  have hEc : E.card ≤ Fs.card * 3 := by
    have : E.card ≤ (Fs.sigma fun S => S).card := by
      refine card_le_card_of_injOn (fun e => (⟨F e, e.1⟩ : Σ _ : Finset (Vx n), Vx n)) ?_ ?_
      · intro e he
        exact mem_sigma.2 ⟨mem_image_of_mem _ he, by simp [F]⟩
      · rintro ⟨p, q⟩ he ⟨p', q'⟩ he' h
        have a := hE' _ he; have a' := hE' _ he'
        simp only [Sigma.mk.injEq, F, heq_eq_eq] at h
        obtain ⟨h1, rfl⟩ := h
        generalize D.nx (p, q) = r at *
        generalize D.nx (p, q') = r' at *
        simp only at a a'
        by_contra hne
        have hq : q' ≠ q := fun h => hne (by rw [h])
        have m1 : q' ∈ ({p, q, r} : Finset (Vx n)) := by rw [h1]; simp
        have m2 : r' ∈ ({p, q, r} : Finset (Vx n)) := by rw [h1]; simp
        simp only [mem_insert, mem_singleton] at m1 m2
        have e1 : q' = r := (m1.resolve_left a'.ne.1.symm).resolve_left hq
        subst e1
        have e2 : r' = q := (m2.resolve_left a'.ne.2.2).resolve_right a'.ne.2.1.symm
        subst e2
        have := a.1; have := a'.1
        have : D.area p q' r' = - D.area p r' q' := by unfold area; ring
        linarith
    rw [card_sigma] at this
    rwa [sum_const_nat (m := 3) (fun S hS => (h3 S hS).1)] at this
  have : D.dE.card ≤ E.card + (Outer n).card := by
    refine (card_le_card ?_).trans (card_union_le E (Outer n))
    intro e he
    by_cases h : e ∈ Outer n
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.2 ⟨he, h⟩)
  have h4 : (Outer n).card ≤ 4 := card_le_four
  omega

open Classical in
theorem card_dG (z : Config n) :
    (univ.filter fun e : Vx n × Vx n => (CG z).Adj e.1 e.2).card = 2 * contacts z + 8 := by
  set X := univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ Tan z p.1 p.2
  set Y := univ.filter fun p : Fin n × Side => Touch z p.1 p.2
  set Z := univ.filter fun p : Side × Side => p.1.1 ≠ p.2.1
  have hZ : Z.card = 8 := by decide +revert
  have : (univ.filter fun e : Vx n × Vx n => (CG z).Adj e.1 e.2) =
      ((X.image fun p => (Sum.inl p.1, Sum.inl p.2)) ∪ X.image fun p => (Sum.inl p.2, Sum.inl p.1)) ∪
      ((Y.image fun p => (Sum.inl p.1, Sum.inr p.2)) ∪ Y.image fun p => (Sum.inr p.2, Sum.inl p.1)) ∪
      Z.image fun p => (Sum.inr p.1, Sum.inr p.2) := by
    ext ⟨p, q⟩
    rcases p with i | s <;> rcases q with j | t
    · simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.mk.injEq, Sum.inl.injEq,
        reduceCtorEq, and_false, false_and, exists_false, or_false, X, Prod.exists]
      constructor
      · intro h
        rcases lt_or_gt_of_ne (show i ≠ j from h.1) with l | l
        · exact .inl ⟨i, j, ⟨l, h⟩, rfl, rfl⟩
        · exact .inr ⟨j, i, ⟨l, h.symm⟩, rfl, rfl⟩
      · rintro (⟨a, b, h, rfl, rfl⟩ | ⟨a, b, h, rfl, rfl⟩)
        · exact h.2
        · exact h.2.symm
    · have e : (CG z).Adj (.inl i) (.inr t) = Touch z i t := rfl
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.mk.injEq, e,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, false_and, exists_false, or_false,
        false_or, Y]
      exact ⟨fun h => ⟨(i, t), h, rfl, rfl⟩, by rintro ⟨a, h, rfl, rfl⟩; exact h⟩
    · have e : (CG z).Adj (.inr s) (.inl j) = Touch z j s := rfl
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.mk.injEq, e,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, false_and, exists_false, or_false,
        false_or, Y]
      exact ⟨fun h => ⟨(j, s), h, rfl, rfl⟩, by rintro ⟨a, h, rfl, rfl⟩; exact h⟩
    · have e : (CG z).Adj (.inr s) (.inr t) = (s.1 ≠ t.1) := rfl
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.mk.injEq, e,
        Sum.inr.injEq, reduceCtorEq, and_false, false_and, exists_false,
        false_or, Z]
      exact ⟨fun h => ⟨(s, t), h, rfl, rfl⟩, by rintro ⟨a, h, rfl, rfl⟩; exact h⟩
  rw [this, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint,
    card_union_of_disjoint, card_image_of_injective, card_image_of_injective,
    card_image_of_injective, card_image_of_injective, card_image_of_injective, hZ]
  · unfold contacts; ring
  all_goals first
    | (rintro ⟨a, b⟩ ⟨c, d⟩ h; simp at h; simp [h])
    | skip
  · rw [disjoint_left]; rintro _ h h'
    obtain ⟨a, _, rfl⟩ := mem_image.1 h
    obtain ⟨b, _, h⟩ := mem_image.1 h'
    simp at h
  · rw [disjoint_left]; rintro _ h h'
    obtain ⟨a, ha, rfl⟩ := mem_image.1 h
    obtain ⟨b, hb, h⟩ := mem_image.1 h'
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    have := (mem_filter.1 ha).2.1; have := (mem_filter.1 hb).2.1
    rw [h.1, h.2] at this
    exact lt_asymm this ‹_›
  · rw [disjoint_left]; rintro _ h h'
    rcases mem_union.1 h with h | h <;> rcases mem_union.1 h' with h' | h' <;>
    · obtain ⟨a, _, rfl⟩ := mem_image.1 h
      obtain ⟨b, _, h⟩ := mem_image.1 h'
      simp at h
  · rw [disjoint_left]; rintro _ h h'
    obtain ⟨b, _, rfl⟩ := mem_image.1 h'
    simp at h

open Classical in
theorem card_Ad (hD : Good z D) (hG : D.Generic) :
    2 * contacts z + (D.Ad (CG z)).card ≤ 6 * n + 2 := by
  have h1 := card_dE hD.placed hG
  have h2 := card_dG z
  have h3 : D.dE = (univ.filter fun e : Vx n × Vx n => (CG z).Adj e.1 e.2) ∪ D.Ad (CG z) := by
    ext ⟨p, q⟩
    simp only [dE, Ad, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro h; by_cases h' : (CG z).Adj p q
      · exact .inl h'
      · exact .inr ⟨h.1, h.2, h'⟩
    · rintro (h | h)
      · exact ⟨h.ne, hD.edge p q h⟩
      · exact ⟨h.1, h.2.1⟩
  rw [h3, card_union_of_disjoint] at h1
  · omega
  · rw [disjoint_left]; intro e h h'
    exact (mem_filter.1 h').2.2.2 (mem_filter.1 h).2

/-- A contact between discs of different clusters. -/
def Inter {C : Type*} (z : Config n) (cl : Fin n → C) (i j : Fin n) : Prop :=
  Tan z i j ∧ cl i ≠ cl j

/-- A contact inside a cluster, or with a side. -/
def Inner {C : Type*} (z : Config n) (cl : Fin n → C) (i : Fin n) (v : Vx n) : Prop :=
  (CG z).Adj (.inl i) v ∧ ∀ j, v = .inl j → cl j = cl i

/-- No vertex is adjacent to both ends of an interface. -/
def NoTri {C : Type*} (z : Config n) (cl : Fin n → C) : Prop :=
  ∀ i j v, Inter z cl i j → (CG z).Adj v (.inl i) → ¬ (CG z).Adj v (.inl j)

section
variable {C : Type*} {cl : Fin n → C}

theorem Inter.symm {i j : Fin n} (h : Inter z cl i j) : Inter z cl j i := ⟨h.1.symm, h.2.symm⟩

theorem inner_or_inter {i : Fin n} {v : Vx n} (h : (CG z).Adj (.inl i) v) :
    Inner z cl i v ∨ ∃ j, v = .inl j ∧ Inter z cl i j := by
  by_cases hc : ∀ j, v = .inl j → cl j = cl i
  · exact .inl ⟨h, hc⟩
  · push Not at hc
    obtain ⟨j, rfl, hj⟩ := hc
    exact .inr ⟨j, rfl, h, hj.symm⟩

theorem inter_bad (hD : Good z D) (hG : D.Generic) (tri : NoTri z cl) {i j : Fin n}
    (h : Inter z cl i j) : (Sum.inl i, Sum.inl j) ∈ D.Bad (CG z) := by
  have ha : (CG z).Adj (.inl i) (.inl j) := h.1
  obtain ⟨r, hr⟩ := lf_disc hD.placed hG ha.ne (hD.edge _ _ ha) (.inl ⟨i, rfl⟩)
  refine mem_Bad.2 ⟨ha, r, hr, ?_⟩
  by_contra hc
  push Not at hc
  exact tri i j r h hc.2 hc.1.symm

/-- Leaving the contacts of a cluster around a disc, on each side, gives a bad edge. -/
theorem inner_bad (hD : Good z D) (hG : D.Generic) (tri : NoTri z cl) {x j : Fin n} {v : Vx n}
    (h : Inter z cl x j) (hv : Inner z cl x v) :
    (∃ s, Inner z cl x s ∧ (.inl x, s) ∈ D.Bad (CG z)) ∧
      ∃ s, Inner z cl x s ∧ (s, .inl x) ∈ D.Bad (CG z) := by
  classical
  have ha : (CG z).Adj (.inl x) (.inl j) := h.1
  have hj : ¬ Inner z cl x (.inl j) := fun hh => h.2 (hh.2 j rfl).symm
  constructor
  · by_contra hc
    push Not at hc
    have := turn hG (v := .inl x) (u := .inl j) (S := univ.filter fun s => Inner z cl x s)
      ⟨v, by simpa using hv⟩ (by simp only [mem_filter, mem_univ, true_and]
                                 exact fun h => h.1.ne rfl) ?_ ha.ne.symm (hD.edge _ _ ha)
    · exact hj (by simpa using this)
    · intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs
      obtain ⟨r, hr⟩ := lf_disc hD.placed hG hs.1.ne (hD.edge _ _ hs.1) (.inl ⟨x, rfl⟩)
      refine ⟨r, ?_, hr⟩
      simp only [mem_filter, mem_univ, true_and]
      by_contra hn
      refine hc s hs (mem_Bad.2 ⟨hs.1, r, hr, ?_⟩)
      by_contra hc'
      push Not at hc'
      rcases inner_or_inter (cl := cl) hc'.2.symm with h' | ⟨k, rfl, hk⟩
      · exact hn h'
      · exact tri x k s hk hs.1.symm hc'.1
  · by_contra hc
    push Not at hc
    have := turn hG (v := .inl x) (u := v)
      (S := univ.filter fun s => s ≠ .inl x ∧ D.Face {.inl x, s} ∧ ¬ Inner z cl x s)
      ⟨.inl j, by simpa using ⟨by simpa using ha.ne.symm, hD.edge _ _ ha, hj⟩⟩ (by simp) ?_
      hv.1.ne.symm (hD.edge _ _ hv.1)
    · exact (mem_filter.1 this).2.2.2 hv
    · intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs
      obtain ⟨r, hr⟩ := lf_disc hD.placed hG hs.1.symm hs.2.1 (.inl ⟨x, rfl⟩)
      refine ⟨r, ?_, hr⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨hr.ne.2.2, by have := hr.rot.rot.rot.rot.edge; rwa [pair_comm] at this, ?_⟩
      intro hn
      refine hc r hn (mem_Bad.2 ⟨hn.1.symm, s, hr.rot.rot, ?_⟩)
      by_contra hc'
      push Not at hc'
      rcases inner_or_inter (cl := cl) hc'.1 with h' | ⟨k, rfl, hk⟩
      · exact hs.2.2 h'
      · exact tri x k r hk hn.1.symm hc'.2.symm

open Classical in
/-- Interfaces and clusters touching a side give bad edges. -/
theorem card_bad_ge (hD : Good z D) (hG : D.Generic) (tri : NoTri z cl) (Sg : Finset C)
    (hs : ∀ c ∈ Sg, ∃ x, cl x = c ∧ (∃ j, Inter z cl x j) ∧ ∃ v, Inner z cl x v) :
    (univ.filter fun p : Fin n × Fin n => Inter z cl p.1 p.2).card + 2 * Sg.card
      ≤ (D.Bad (CG z)).card := by
  have ch : ∀ c : Sg, ∃ x s t, cl x = c.1 ∧ Inner z cl x s ∧ (.inl x, s) ∈ D.Bad (CG z) ∧
      Inner z cl x t ∧ (t, .inl x) ∈ D.Bad (CG z) := by
    rintro ⟨c, hc⟩
    obtain ⟨x, h1, ⟨j, hj⟩, v, hv⟩ := hs c hc
    obtain ⟨⟨s, h2, h3⟩, t, h4, h5⟩ := inner_bad hD hG tri hj hv
    exact ⟨x, s, t, h1, h2, h3, h4, h5⟩
  choose X S T h1 h2 h3 h4 h5 using ch
  set I := univ.filter fun p : Fin n × Fin n => Inter z cl p.1 p.2
  have i1 : ((I.image fun p => ((Sum.inl p.1 : Vx n), (Sum.inl p.2 : Vx n))) ∪
      ((univ.image fun c => ((Sum.inl (X c) : Vx n), S c)) ∪
        univ.image fun c => (T c, (Sum.inl (X c) : Vx n)))) ⊆ D.Bad (CG z) := by
    intro e he
    simp only [mem_union, mem_image, mem_univ, true_and] at he
    rcases he with ⟨p, hp, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact inter_bad hD hG tri (mem_filter.1 hp).2
    · exact h3 c
    · exact h5 c
  have inj : ∀ c c', X c = X c' → c = c' := fun c c' h => by
    apply Subtype.ext; rw [← h1 c, ← h1 c', h]
  have := card_le_card i1
  rw [card_union_of_disjoint, card_union_of_disjoint, card_image_of_injective,
    card_image_of_injective, card_image_of_injective] at this
  · simp only [card_univ, Fintype.card_coe] at this; omega
  · intro c c' h; exact inj _ _ (Sum.inl_injective (Prod.mk.inj h).2)
  · intro c c' h; exact inj _ _ (Sum.inl_injective (Prod.mk.inj h).1)
  · rintro ⟨a, b⟩ ⟨c, d⟩ h; simp at h; simp [h]
  · rw [disjoint_left]; rintro _ h h'
    obtain ⟨c, _, rfl⟩ := mem_image.1 h
    obtain ⟨c', _, h⟩ := mem_image.1 h'
    simp only [Prod.mk.injEq] at h
    have e := (h2 c).2 _ h.2.symm
    have e' := inj c' c (by
      have : c' = c := Subtype.ext (by rw [← h1 c, ← h1 c', e])
      rw [this])
    subst e'
    exact (h4 c').1.ne h.1.symm
  · rw [disjoint_left]; rintro _ h h'
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := mem_image.1 h
    have hp : Inter z cl i j := (mem_filter.1 hp).2
    simp only [mem_union, mem_image, mem_univ, true_and, Prod.mk.injEq, Sum.inl.injEq] at h'
    rcases h' with ⟨c, rfl, k⟩ | ⟨c, k, rfl⟩
    · exact hp.2 ((h2 c).2 _ k).symm
    · exact hp.2 ((h4 c).2 _ k)

open Classical in
/-- The inequality between contacts, interfaces and clusters touching the sides. -/
theorem count_main (hz : Feasible z) (hp : ∀ i, 0 < (z i).2) (tri : NoTri z cl) (Sg : Finset C)
    (hs : ∀ c ∈ Sg, ∃ x, cl x = c ∧ (∃ j, Inter z cl x j) ∧ ∃ v, Inner z cl x v) :
    (univ.filter fun p : Fin n × Fin n => Inter z cl p.1 p.2).card + 2 * Sg.card + 4 * contacts z
      ≤ 12 * n + 4 ∧ contacts z ≤ 3 * n + 1 := by
  obtain ⟨D, hD, hG⟩ := exists_good_generic hz hp
  have a := card_Ad hD hG
  have b := card_bad (D := D) (CG z)
  have c := card_bad_ge hD hG tri Sg hs
  omega

end

end Disks
