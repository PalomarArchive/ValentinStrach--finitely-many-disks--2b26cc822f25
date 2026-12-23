/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Disks.Count
public import Disks.Positive

/-!
# The two quadrilaterals

Two clusters at opposite corners, one interface `a b`, and at least `3 n - 1` contacts: all the
other discs lie in the two corner squares behind `a` and `b`.
-/

@[expose] public section


open Finset

set_option linter.unusedSectionVars false

namespace Disks

open Lift

variable {n : ℕ} {z : Config n} {D : Lift (Vx n)} {C : Type*} {cl : Fin n → C}

theorem quad (hD : Good z D) (hG : D.Generic) (tri : NoTri z cl)
    (one : ∀ u v w, D.Lf u v w → ¬ (CG z).Adj u v → (CG z).Adj v w)
    {a b : Fin n} (hab : Inter z cl a b) (hcl : ∀ i, cl i = cl a ∨ cl i = cl b)
    (uniq : ∀ i j, Inter z cl i j → (i = a ∧ j = b) ∨ (i = b ∧ j = a))
    (excl : ∀ i j s, Touch z i s → Touch z j s → cl i = cl j) :
    ∃ s t : Side, Touch z a s ∧ Touch z b t ∧ s.1 ≠ t.1 ∧
      ((D.Lf (.inl a) (.inl b) (.inr t) ∧ D.Lf (.inl a) (.inr t) (.inr s)) ∨
        (D.Lf (.inl a) (.inl b) (.inr s) ∧ D.Lf (.inr s) (.inl b) (.inr t))) := by
  have ha : (CG z).Adj (.inl a) (.inl b) := hab.1
  have nab : a ≠ b := hab.1.1
  obtain ⟨x, hx⟩ := lf_disc hD.placed hG ha.ne (hD.edge _ _ ha) (.inl ⟨a, rfl⟩)
  by_cases hb : (CG z).Adj x (.inl b)
  · have hna : ¬ (CG z).Adj (.inl a) x := fun h => tri a b x hab h.symm hb
    have f : D.Face {.inl a, x} := by have := hx.rot.edge; rwa [pair_comm] at this
    obtain ⟨y, hy⟩ := lf_disc hD.placed hG hx.ne.2.2.symm f (.inl ⟨a, rfl⟩)
    have gxy : (CG z).Adj x y := one _ _ _ hy hna
    have gya : (CG z).Adj y (.inl a) := by
      by_contra h; exact hna (one _ _ _ hy.rot.rot h)
    have hyb : y ≠ .inl b := by
      rintro rfl
      have h1 := hx.1; have h2 := hy.1
      have : D.area (.inl a) x (.inl b) = - D.area (.inl a) (.inl b) x := by unfold area; ring
      linarith
    rcases x with k | t
    · have hka : k ≠ a := fun h => hx.ne.2.2 (by rw [h])
      have hkb : k ≠ b := fun h => hx.ne.2.1 (by rw [h])
      have ck : cl k = cl b := by
        by_contra h
        rcases uniq k b ⟨hb, h⟩ with ⟨h, -⟩ | ⟨h, -⟩
        · exact hka h
        · exact hkb h
      rcases y with l | s
      · have hla : l ≠ a := fun h => gya.ne (by rw [h])
        have hlb : l ≠ b := fun h => hyb (by rw [h])
        rcases hcl l with h | h
        · rcases uniq k l ⟨gxy, by rw [ck, h]; exact hab.2.symm⟩ with ⟨h, -⟩ | ⟨h, -⟩
          · exact absurd h hka
          · exact absurd h hkb
        · rcases uniq l a ⟨gya, by rw [h]; exact hab.2.symm⟩ with ⟨h, -⟩ | ⟨h, -⟩
          · exact absurd h hla
          · exact absurd h hlb
      · exact absurd ((excl a k s gya gxy).trans ck) hab.2
    · rcases y with l | s
      · have hla : l ≠ a := fun h => gya.ne (by rw [h])
        have hlb : l ≠ b := fun h => hyb (by rw [h])
        have h : cl l = cl b := excl l b t gxy hb
        rcases uniq l a ⟨gya, by rw [h]; exact hab.2.symm⟩ with ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h hla
        · exact absurd h hlb
      · exact ⟨s, t, gya, hb, Ne.symm gxy, .inl ⟨hx, hy⟩⟩
  · have hxa : (CG z).Adj x (.inl a) := one _ _ _ hx.rot fun h => hb h.symm
    have f : D.Face {x, .inl b} := by have := hx.edge; rwa [pair_comm] at this
    obtain ⟨y, hy⟩ := lf_disc hD.placed hG hx.ne.2.1.symm f (.inr ⟨b, rfl⟩)
    have gby : (CG z).Adj (.inl b) y := one _ _ _ hy hb
    have gyx : (CG z).Adj y x := by
      by_contra h; exact hb (one _ _ _ hy.rot.rot h)
    have hya : y ≠ .inl a := by
      rintro rfl
      have h1 := hx.1; have h2 := hy.1
      have : D.area x (.inl b) (.inl a) = - D.area (.inl a) (.inl b) x := by unfold area; ring
      linarith
    rcases x with k | s
    · have hka : k ≠ a := fun h => hx.ne.2.2 (by rw [h])
      have hkb : k ≠ b := fun h => hx.ne.2.1 (by rw [h])
      have ck : cl k = cl a := by
        by_contra h
        rcases uniq k a ⟨hxa, h⟩ with ⟨h, -⟩ | ⟨h, -⟩
        · exact hka h
        · exact hkb h
      rcases y with l | t
      · have hla : l ≠ a := fun h => hya (by rw [h])
        have hlb : l ≠ b := fun h => gby.ne (by rw [h])
        rcases hcl l with h | h
        · rcases uniq l b ⟨gby.symm, by rw [h]; exact hab.2⟩ with ⟨h, -⟩ | ⟨h, -⟩
          · exact absurd h hla
          · exact absurd h hlb
        · rcases uniq k l ⟨gyx.symm, by rw [ck, h]; exact hab.2⟩ with ⟨h, -⟩ | ⟨h, -⟩
          · exact absurd h hka
          · exact absurd h hkb
      · exact absurd (ck.symm.trans (excl k b t gyx gby)) hab.2
    · rcases y with l | t
      · have hla : l ≠ a := fun h => hya (by rw [h])
        have hlb : l ≠ b := fun h => gby.ne (by rw [h])
        have h : cl l = cl a := excl l a s gyx hxa
        rcases uniq l b ⟨gby.symm, by rw [h]; exact hab.2⟩ with ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h hla
        · exact absurd h hlb
      · exact ⟨s, t, hxa, gby, Ne.symm gyx, .inr ⟨hx, hy⟩⟩

/-- A triangle which is a face does not contain another vertex. -/
theorem no_vertex (hD : Good z D) {p q r : Vx n} {k : Fin n} (h : D.Lf p q r)
    (h1 : (.inl k : Vx n) ≠ p) (h2 : (.inl k : Vx n) ≠ q) (h3 : (.inl k : Vx n) ≠ r)
    (a1 : 0 ≤ D.area p q (.inl k)) (a2 : 0 ≤ D.area q r (.inl k))
    (a3 : 0 ≤ D.area r p (.inl k)) : False := by
  have h0 := h.1
  refine vertex_not_mem h.2 (hD.single k) (p := p) (q := q) (r := r) (by simp) (by simp) (by simp)
    (by simp [h1, h2, h3]) (α := D.area q r (.inl k) / D.area p q r)
    (β := D.area r p (.inl k) / D.area p q r) (γ := D.area p q (.inl k) / D.area p q r)
    (by positivity) (by positivity) (by positivity) ?_ ?_ ?_
  all_goals
    field_simp
    unfold area
    ring

/-- A quadrilateral cut in two faces by one of its diagonals contains no vertex. -/
theorem quad_empty (hD : Good z D) {p q r s : Vx n} {k : Fin n}
    (h1 : (.inl k : Vx n) ≠ p) (h2 : (.inl k : Vx n) ≠ q) (h3 : (.inl k : Vx n) ≠ r)
    (h4 : (.inl k : Vx n) ≠ s)
    (h : (D.Lf p q r ∧ D.Lf p r s) ∨ (D.Lf p q s ∧ D.Lf s q r))
    (a1 : 0 < D.area p q (.inl k)) (a2 : 0 < D.area q r (.inl k))
    (a3 : 0 < D.area r s (.inl k)) (a4 : 0 < D.area s p (.inl k)) : False := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · rcases le_total 0 (D.area p r (.inl k)) with t | t
    · exact no_vertex hD h' h1 h3 h4 t a3.le a4.le
    · exact no_vertex hD h h1 h2 h3 a1.le a2.le (by rw [area_swap]; linarith)
  · rcases le_total 0 (D.area s q (.inl k)) with t | t
    · exact no_vertex hD h' h4 h2 h3 t a2.le a3.le
    · exact no_vertex hD h h1 h2 h4 a1.le (by rw [area_swap]; linarith) a4.le

/-- A disc with its centre in a corner square and disjoint from the corner disc is inside the
corner square. -/
theorem in_corner {r v x y : ℝ} (hv : 0 < v) (hx : v ≤ x) (hy : v ≤ y) (hxr : x ≤ r) (hyr : y ≤ r)
    (h : (r + v) ^ 2 ≤ (r - x) ^ 2 + (r - y) ^ 2) : x + v ≤ r := by
  by_contra hc
  push Not at hc
  have h1 : (r - x) ^ 2 ≤ v ^ 2 := by
    apply pow_le_pow_left₀ <;> linarith
  have h2 : (r - y) ^ 2 ≤ (r - v) ^ 2 := by
    apply pow_le_pow_left₀ <;> linarith
  nlinarith

theorem two_clusters_false (hz : z ∈ Optimal n) (h3 : 3 ≤ n) (tri : NoTri z cl)
    {a b : Fin n} (hab : Inter z cl a b) (hcl : ∀ i, cl i = cl a ∨ cl i = cl b)
    (uniq : ∀ i j, Inter z cl i j → (i = a ∧ j = b) ∨ (i = b ∧ j = a))
    (sides : ∀ i s, Touch z i s → (cl i = cl a ↔ s.2 = false))
    (ia : ∃ v, Inner z cl a v) (ib : ∃ v, Inner z cl b v) (hc : 3 * n ≤ contacts z + 1) :
    False := by
  classical
  have hf := hz.1
  have hp := radius_pos hz
  obtain ⟨D, hD, hG⟩ := exists_good_generic hf hp
  have P := hD.placed
  have c1 := card_Ad hD hG
  have c2 := card_bad_ge hD hG tri {cl a, cl b} (by
    intro c hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact ⟨a, rfl, ⟨b, hab⟩, ia⟩
    · exact ⟨b, rfl, ⟨a, hab.symm⟩, ib⟩)
  have nab : a ≠ b := hab.1.1
  have c3 : 2 ≤ (univ.filter fun p : Fin n × Fin n => Inter z cl p.1 p.2).card := by
    rw [← card_pair (show (a, b) ≠ (b, a) from fun h => nab (Prod.mk.inj h).1)]
    refine card_le_card fun p hp => ?_
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · simpa using hab
    · simpa using hab.symm
  rw [card_pair hab.2] at c2
  have one : ∀ u v w, D.Lf u v w → ¬ (CG z).Adj u v → (CG z).Adj v w := fun u v w h =>
    one_added (by omega) (by omega) h
  have excl : ∀ i j s, Touch z i s → Touch z j s → cl i = cl j := by
    intro i j s hi hj
    have h1 := sides i s hi; have h2 := sides j s hj
    rcases hcl i with e | e <;> rcases hcl j with e' | e'
    · rw [e, e']
    · exact absurd (h2.2 (h1.1 e)) (by rw [e']; exact hab.2.symm)
    · exact absurd (h1.2 (h2.1 e')) (by rw [e]; exact hab.2.symm)
    · rw [e, e']
  have sa : ∀ s, Touch z a s → s.2 = false := fun s h => (sides a s h).1 rfl
  have sb : ∀ s, Touch z b s → s.2 = true := fun s h => by
    by_contra h'
    exact hab.2.symm ((sides b s h).2 (by simpa using h'))
  -- the left quadrilateral
  obtain ⟨aL, bT, Q1⟩ : Touch z a (0, false) ∧ Touch z b (1, true) ∧
      ((D.Lf (.inl a) (.inl b) sT ∧ D.Lf (.inl a) sT sL) ∨
        (D.Lf (.inl a) (.inl b) sL ∧ D.Lf sL (.inl b) sT)) := by
    obtain ⟨⟨s, s'⟩, ⟨t, t'⟩, h1, h2, h3, h4⟩ := quad hD hG tri one hab hcl uniq excl
    have e1 : s' = false := sa _ h1
    have e2 : t' = true := sb _ h2
    subst e1 e2
    have w1 := P.BR (.inl a) (by simp) (by simp)
    have w2 := P.BR (.inl b) (by simp) (by simp)
    fin_cases s <;> fin_cases t
    · exact absurd rfl h3
    · exact ⟨h1, h2, h4⟩
    · exfalso
      rcases h4 with ⟨-, h4⟩ | ⟨-, h4⟩
      · have := h4.1
        have e : D.area (.inl a) sR sB = - D.area sB sR (.inl a) := by unfold area; ring
        change 0 < D.area (.inl a) sR sB at this
        linarith
      · have := h4.1
        have e : D.area sB (.inl b) sR = - D.area sB sR (.inl b) := by unfold area; ring
        change 0 < D.area sB (.inl b) sR at this
        linarith
    · exact absurd rfl h3
  obtain ⟨aB, bR, Q2⟩ : Touch z a (1, false) ∧ Touch z b (0, true) ∧
      ((D.Lf (.inl b) (.inl a) sB ∧ D.Lf (.inl b) sB sR) ∨
        (D.Lf (.inl b) (.inl a) sR ∧ D.Lf sR (.inl a) sB)) := by
    obtain ⟨⟨t, t'⟩, ⟨s, s'⟩, h1, h2, h3, h4⟩ := quad hD hG tri one hab.symm
      (fun i => (hcl i).symm) (fun i j h => (uniq i j h).symm) excl
    have e1 : s' = false := sa _ h2
    have e2 : t' = true := sb _ h1
    subst e1 e2
    have w1 := P.TL (.inl a) (by simp) (by simp)
    have w2 := P.TL (.inl b) (by simp) (by simp)
    fin_cases s <;> fin_cases t
    · exact absurd rfl h3
    · exfalso
      rcases h4 with ⟨-, h4⟩ | ⟨-, h4⟩
      · have := h4.1
        have e : D.area (.inl b) sL sT = - D.area sT sL (.inl b) := by unfold area; ring
        change 0 < D.area (.inl b) sL sT at this
        linarith
      · have := h4.1
        have e : D.area sT (.inl a) sL = - D.area sT sL (.inl a) := by unfold area; ring
        change 0 < D.area sT (.inl a) sL at this
        linarith
    · exact ⟨h2, h1, h4⟩
    · exact absurd rfl h3
  have ra : (z a).2 < 1 / 2 := by
    by_contra h
    have h1 := hf.high a 0
    have h2 : (z a).1 0 = (z a).2 := aL
    have : Touch z a (0, true) := by
      show (z a).1 0 = 1 - (z a).2
      linarith
    exact absurd (sa _ this) (by simp)
  have rb : (z b).2 < 1 / 2 := by
    by_contra h
    have h1 := hf.low b 0
    have h2 : (z b).1 0 = 1 - (z b).2 := bR
    have : Touch z b (0, false) := by
      show (z b).1 0 = (z b).2
      linarith
    exact absurd (sb _ this) (by simp)
  have a0 : (z a).1 0 = (z a).2 := aL
  have a1 : (z a).1 1 = (z a).2 := aB
  have b0 : (z b).1 0 = 1 - (z b).2 := bR
  have b1 : (z b).1 1 = 1 - (z b).2 := bT
  have tan := hab.1.sq
  obtain ⟨i, hi⟩ : ∃ i, i ∉ ({a, b} : Finset (Fin n)) := by
    by_contra hc
    push Not at hc
    have h1 := card_le_card (fun i _ => hc i : (univ : Finset (Fin n)) ⊆ {a, b})
    rw [card_univ, Fintype.card_fin, card_pair nab] at h1
    omega
  simp only [mem_insert, mem_singleton, not_or] at hi
  refine not_optimal_of_diagonal hi.1 hi.2 ra rb (Fin.forall_fin_two.2 ⟨a0, a1⟩)
    (Fin.forall_fin_two.2 ⟨b0, b1⟩) ?_ hz
  intro k ka kb
  have n1 : (.inl k : Vx n) ≠ .inl a := fun h => ka (Sum.inl_injective h)
  have n2 : (.inl k : Vx n) ≠ .inl b := fun h => kb (Sum.inl_injective h)
  -- neither quadrilateral contains the centre
  have E1 : ¬ ((z a).2 < (z k).1 1 ∧ (z k).1 0 < 1 - (z b).2 ∧ (z k).1 0 < (z k).1 1) := by
    rintro ⟨u1, u2, u3⟩
    obtain ⟨g1, g2, g3⟩ := P.tl a b k (by rw [a1]; exact u1) (by rw [b0]; exact u2) (by
      unfold carea; rw [a0, a1, b0, b1]; nlinarith)
    exact quad_empty hD n1 n2 (by simp) (by simp) Q1 g2 g3 (P.TL _ (by simp) (by simp)) g1
  have E2 : ¬ ((z a).2 < (z k).1 0 ∧ (z k).1 1 < 1 - (z b).2 ∧ (z k).1 1 < (z k).1 0) := by
    rintro ⟨u1, u2, u3⟩
    obtain ⟨g1, g2, g3⟩ := P.br a b k (by rw [b1]; exact u2) (by rw [a0]; exact u1) (by
      unfold carea; rw [a0, a1, b0, b1]; nlinarith)
    exact quad_empty hD n2 n1 (by simp) (by simp) Q2 g2 g1 (P.BR _ (by simp) (by simp)) g3
  have da := apart_sq hf ka
  have db := apart_sq hf kb
  rw [a0, a1, b0, b1] at tan
  rw [a0, a1] at da
  rw [b0, b1] at db
  have l0 := hf.low k 0; have l1 := hf.low k 1; have u0 := hf.high k 0; have u1 := hf.high k 1
  have pk := hp k; have pa := hp a; have pb := hp b
  suffices hs : ((z k).1 0 + (z k).2 ≤ (z a).2 ∧ (z k).1 1 + (z k).2 ≤ (z a).2) ∨
      (1 - (z b).2 ≤ (z k).1 0 - (z k).2 ∧ 1 - (z b).2 ≤ (z k).1 1 - (z k).2) by
    rcases hs with h | h
    · exact .inl (Fin.forall_fin_two.2 h)
    · exact .inr (Fin.forall_fin_two.2 h)
  generalize (z k).1 0 = x at *
  generalize (z k).1 1 = y at *
  generalize (z k).2 = v at *
  generalize (z a).2 = r at *
  generalize (z b).2 = s at *
  have cor : (x ≤ r ∧ y ≤ r) ∨ (1 - s ≤ x ∧ 1 - s ≤ y) := by
    rcases lt_trichotomy x y with h | h | h
    · by_cases h1 : y ≤ r
      · exact .inl ⟨by linarith, h1⟩
      · by_cases h2 : 1 - s ≤ x
        · exact .inr ⟨h2, by linarith⟩
        · push Not at h1 h2; exact absurd ⟨h1, h2, h⟩ E1
    · subst h
      by_contra hc
      push Not at hc
      have h1 : r < x := by by_contra h; push Not at h; exact absurd (hc.1 h) (by linarith)
      have h2 : x < 1 - s := by by_contra h; push Not at h; exact absurd (hc.2 h) (by linarith)
      -- between the two discs on the diagonal
      have q : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have q0 := Real.sqrt_nonneg 2
      have w1 : r + v ≤ √2 * (x - r) :=
        le_of_sq_le_sq (by rw [mul_pow, q]; linarith) (mul_nonneg q0 (by linarith))
      have w2 : s + v ≤ √2 * (1 - s - x) :=
        le_of_sq_le_sq (by rw [mul_pow, q]; linarith) (mul_nonneg q0 (by linarith))
      have w3 : √2 * (1 - s - r) ≤ r + s :=
        le_of_sq_le_sq (by rw [mul_pow, q]; linarith) (by linarith)
      nlinarith
    · by_cases h1 : x ≤ r
      · exact .inl ⟨h1, by linarith⟩
      · by_cases h2 : 1 - s ≤ y
        · exact .inr ⟨by linarith, h2⟩
        · push Not at h1 h2; exact absurd ⟨h1, h2, h⟩ E2
  rcases cor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨in_corner pk l0 l1 h1 h2 (by linarith), in_corner pk l1 l0 h2 h1 (by linarith)⟩
  · have g1 := in_corner (r := s) (x := 1 - x) (y := 1 - y) pk (by linarith) (by linarith)
      (by linarith) (by linarith) (by nlinarith)
    have g2 := in_corner (r := s) (x := 1 - y) (y := 1 - x) pk (by linarith) (by linarith)
      (by linarith) (by linarith) (by nlinarith)
    exact .inr ⟨by linarith, by linarith⟩

end Disks
