/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Disks.Perturb
public import Disks.Replace

/-!
# The contact graph is contained in a regular triangulation

The four sides are replaced by far points. The contact point of two discs has power zero with respect
to them and positive power with respect to all the others, so every contact is an edge.
-/

@[expose] public section


open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace Disks

/-- Discs and sides. -/
abbrev Vx (n : ℕ) := Fin n ⊕ Side

variable {n : ℕ}

theorem Tan.symm {z : Config n} {i j : Fin n} (h : Tan z i j) : Tan z j i :=
  ⟨h.1.symm, by rw [dist_comm, h.2, add_comm]⟩

/-- Contacts, and the four corners. -/
def CG (z : Config n) : SimpleGraph (Vx n) where
  Adj
    | .inl i, .inl j => Tan z i j
    | .inl i, .inr s => Touch z i s
    | .inr s, .inl i => Touch z i s
    | .inr s, .inr t => s.1 ≠ t.1
  symm := by
    refine ⟨?_⟩
    rintro (i | s) (j | t) h
    · exact Tan.symm h
    · exact h
    · exact h
    · exact Ne.symm h
  loopless := by
    refine ⟨?_⟩
    rintro (i | s) h
    · exact h.1 rfl
    · exact h rfl

/-- Homogeneous coordinates. -/
def hX (z : Config n) : Vx n → ℝ
  | .inl i => (z i).1 0
  | .inr s => if s.1 = 0 then (if s.2 then 1 else -1) else 0
def hY (z : Config n) : Vx n → ℝ
  | .inl i => (z i).1 1
  | .inr s => if s.1 = 0 then 0 else (if s.2 then 1 else -1)
def hW (e : ℝ) : Vx n → ℝ
  | .inl _ => 1
  | .inr _ => e
def hH (z : Config n) : Vx n → ℝ
  | .inl i => (z i).1 0 ^ 2 + (z i).1 1 ^ 2 - (z i).2 ^ 2
  | .inr s => if s.2 then 2 else 0

/-- A circle with centre `c` in the square gives a face. -/
theorem hface_of_center {z : Config n} (c : Fin 2 → ℝ) (ρ : ℝ) (S : Finset (Vx n))
    (h1 : ∀ i, .inl i ∈ S → ((z i).1 0 - c 0) ^ 2 + ((z i).1 1 - c 1) ^ 2 - (z i).2 ^ 2 = -ρ)
    (h2 : ∀ i, .inl i ∉ S → -ρ < ((z i).1 0 - c 0) ^ 2 + ((z i).1 1 - c 1) ^ 2 - (z i).2 ^ 2)
    (h3 : ∀ k b, .inr (k, b) ∈ S → c k = if b then 1 else 0)
    (h4 : ∀ k b, .inr (k, b) ∉ S → if b then c k < 1 else 0 < c k) :
    HFace (hX z) (hY z) (hW 0) (hH z) S := by
  refine ⟨2 * c 0, 2 * c 1, -(c 0 ^ 2 + c 1 ^ 2) - ρ, ?_, ?_⟩
  · rintro (i | ⟨k, b⟩) hv
    · have := h1 i hv; simp only [hX, hY, hW, hH]; linarith
    · have := h3 k b hv
      fin_cases k <;> cases b <;> simp_all [hX, hY, hW, hH]
  · rintro (i | ⟨k, b⟩) hv
    · have := h2 i hv; simp only [hX, hY, hW, hH]; linarith
    · have := h4 k b hv
      fin_cases k <;> cases b <;> simp_all [hX, hY, hW, hH]

theorem apart_sq {z : Config n} (hz : Feasible z) {i j : Fin n} (h : i ≠ j) :
    ((z i).2 + (z j).2) ^ 2 ≤ ((z i).1 0 - (z j).1 0) ^ 2 + ((z i).1 1 - (z j).1 1) ^ 2 := by
  rw [← dist_sq]
  exact pow_le_pow_left₀ (add_nonneg (hz.radius_nonneg i) (hz.radius_nonneg j)) (hz.apart i j h) 2

theorem Tan.sq {z : Config n} {i j : Fin n} (h : Tan z i j) :
    ((z i).1 0 - (z j).1 0) ^ 2 + ((z i).1 1 - (z j).1 1) ^ 2 = ((z i).2 + (z j).2) ^ 2 := by
  rw [← dist_sq, h.2]

theorem center_pos {z : Config n} (hz : Feasible z) (hp : ∀ i, 0 < (z i).2) (i : Fin n) (k : Fin 2) :
    0 < (z i).1 k ∧ (z i).1 k < 1 :=
  ⟨by linarith [hp i, hz.low i k], by linarith [hp i, hz.high i k]⟩

/-- A contact point of two discs is outside all the other discs. -/
theorem contact_power {z : Config n} (hz : Feasible z) (hp : ∀ i, 0 < (z i).2) {i j k : Fin n}
    (h : Tan z i j) (hi : k ≠ i) (hj : k ≠ j) {l : ℝ} (hl : l * ((z i).2 + (z j).2) = (z i).2) :
    0 < ((z k).1 0 - ((1 - l) * (z i).1 0 + l * (z j).1 0)) ^ 2
      + ((z k).1 1 - ((1 - l) * (z i).1 1 + l * (z j).1 1)) ^ 2 - (z k).2 ^ 2 := by
  have a := apart_sq hz hi; have b := apart_sq hz hj; have c := h.sq
  have ri := hp i; have rj := hp j; have rk := hp k
  have R : 0 < (z i).2 + (z j).2 := by linarith
  have l0 : 0 < l := by by_contra hc; push Not at hc; nlinarith
  have l1 : 0 < 1 - l := by by_contra hc; push Not at hc; nlinarith
  have hl' : (1 - l) * ((z i).2 + (z j).2) = (z j).2 := by linarith
  have e : ((z k).1 0 - ((1 - l) * (z i).1 0 + l * (z j).1 0)) ^ 2
      + ((z k).1 1 - ((1 - l) * (z i).1 1 + l * (z j).1 1)) ^ 2 =
      (1 - l) * (((z k).1 0 - (z i).1 0) ^ 2 + ((z k).1 1 - (z i).1 1) ^ 2)
      + l * (((z k).1 0 - (z j).1 0) ^ 2 + ((z k).1 1 - (z j).1 1) ^ 2)
      - l * (1 - l) * (((z i).1 0 - (z j).1 0) ^ 2 + ((z i).1 1 - (z j).1 1) ^ 2) := by ring
  rw [e, c]
  have a' := mul_le_mul_of_nonneg_left a l1.le
  have b' := mul_le_mul_of_nonneg_left b l0.le
  have q : (1 - l) * ((z k).2 + (z i).2) ^ 2 + l * ((z k).2 + (z j).2) ^ 2
      - l * (1 - l) * ((z i).2 + (z j).2) ^ 2 - (z k).2 ^ 2
      = 4 * (z k).2 * (l * (z j).2) := by
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = (z i).2 + (z j).2 := ⟨_, rfl⟩
    rw [← hQ] at hl hl' ⊢
    rw [← hl, ← hl']
    ring
  have : 0 < 4 * (z k).2 * (l * (z j).2) := by positivity
  linarith

theorem hface_adj {z : Config n} (hz : Feasible z) (hp : ∀ i, 0 < (z i).2) {p q : Vx n}
    (h : (CG z).Adj p q) : HFace (hX z) (hY z) (hW 0) (hH z) {p, q} := by
  have side : ∀ i s, Touch z i s → HFace (hX z) (hY z) (hW 0) (hH z) {.inl i, .inr s} := by
    rintro i ⟨k, b⟩ h
    refine hface_of_center (Function.update (fun m => (z i).1 m) k (if b then 1 else 0)) 0 _
      ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hj
      subst hj
      simp only [Touch] at h
      fin_cases k <;> cases b <;> simp_all [Function.update]
    · intro j hj
      simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hj
      have a := apart_sq hz hj
      have rj := hp j; have ri := hp i
      simp only [Touch] at h
      have l0 := hz.low j 0; have l1 := hz.low j 1; have h0 := hz.high j 0; have h1 := hz.high j 1
      fin_cases k <;> cases b <;> simp [Function.update] at h ⊢ <;> rw [h] at a
      · rcases l0.lt_or_eq with l | l
        · nlinarith [sq_nonneg ((z j).1 1 - (z i).1 1)]
        · rw [← l] at a ⊢; nlinarith [mul_pos ri rj]
      · have h0' : (z j).2 ≤ 1 - (z j).1 0 := by linarith
        rcases h0'.lt_or_eq with l | l
        · nlinarith [sq_nonneg ((z j).1 1 - (z i).1 1)]
        · have : (z j).1 0 = 1 - (z j).2 := by linarith
          rw [this] at a ⊢; nlinarith [mul_pos ri rj]
      · rcases l1.lt_or_eq with l | l
        · nlinarith [sq_nonneg ((z j).1 0 - (z i).1 0)]
        · rw [← l] at a ⊢; nlinarith [mul_pos ri rj]
      · have h0' : (z j).2 ≤ 1 - (z j).1 1 := by linarith
        rcases h0'.lt_or_eq with l | l
        · nlinarith [sq_nonneg ((z j).1 0 - (z i).1 0)]
        · have : (z j).1 1 = 1 - (z j).2 := by linarith
          rw [this] at a ⊢; nlinarith [mul_pos ri rj]
    · intro k' b' hj
      simp only [mem_insert, mem_singleton, Sum.inr.injEq, reduceCtorEq, false_or,
        Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      simp
    · intro k' b' hj
      simp only [mem_insert, mem_singleton, Sum.inr.injEq, reduceCtorEq, false_or,
        Prod.mk.injEq] at hj
      by_cases hk : k' = k
      · subst hk
        have : b' ≠ b := fun e => hj ⟨rfl, e⟩
        rw [Function.update_self]
        cases b <;> cases b' <;> simp_all
      · rw [Function.update_of_ne hk]
        have := center_pos hz hp i k'
        cases b' <;> simp [this]
  rcases p with i | s <;> rcases q with j | t
  · have h : Tan z i j := h
    have ri := hp i; have rj := hp j
    have R : 0 < (z i).2 + (z j).2 := by linarith
    obtain ⟨l, hl⟩ : ∃ l, l = (z i).2 / ((z i).2 + (z j).2) := ⟨_, rfl⟩
    have hl : l * ((z i).2 + (z j).2) = (z i).2 := by rw [hl]; field_simp
    have hl' : (1 - l) * ((z i).2 + (z j).2) = (z j).2 := by linarith
    have l0 : 0 < l := by by_contra hc; push Not at hc; nlinarith
    have l1 : 0 < 1 - l := by by_contra hc; push Not at hc; nlinarith
    refine hface_of_center (fun k => (1 - l) * (z i).1 k + l * (z j).1 k) 0 _ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_insert, mem_singleton, Sum.inl.injEq] at hk
      have c := h.sq
      rcases hk with rfl | rfl
      · calc _ = l ^ 2 * (((z k).1 0 - (z j).1 0) ^ 2 + ((z k).1 1 - (z j).1 1) ^ 2) - (z k).2 ^ 2 := by
              ring
          _ = (l * ((z k).2 + (z j).2)) ^ 2 - (z k).2 ^ 2 := by rw [c]; ring
          _ = _ := by rw [hl]; ring
      · calc _ = (1 - l) ^ 2 * (((z i).1 0 - (z k).1 0) ^ 2 + ((z i).1 1 - (z k).1 1) ^ 2)
                - (z k).2 ^ 2 := by ring
          _ = ((1 - l) * ((z i).2 + (z k).2)) ^ 2 - (z k).2 ^ 2 := by rw [c]; ring
          _ = _ := by rw [hl']; ring
    · intro k hk
      simp only [mem_insert, mem_singleton, Sum.inl.injEq, not_or] at hk
      rw [neg_zero]
      exact contact_power hz hp h hk.1 hk.2 hl
    · intro k b hk; simp at hk
    · intro k b _
      have a := center_pos hz hp i k; have b' := center_pos hz hp j k
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        nlinarith [mul_pos l1 a.1, mul_pos l0 b'.1]
      · simp only [ite_true]
        nlinarith [mul_pos l1 (sub_pos.2 a.2), mul_pos l0 (sub_pos.2 b'.2)]
  · exact side i t h
  · rw [pair_comm]; exact side j s h
  · obtain ⟨k, b⟩ := s; obtain ⟨k', b'⟩ := t
    have h : k ≠ k' := h
    refine hface_of_center (fun m => if m = k then (if b then 1 else 0) else (if b' then 1 else 0)) 0 _
      ?_ ?_ ?_ ?_
    · intro i hi; simp at hi
    · intro i _
      have rj := hp i
      have l0 := hz.low i 0; have l1 := hz.low i 1; have h0 := hz.high i 0; have h1 := hz.high i 1
      fin_cases k <;> fin_cases k' <;> cases b <;> cases b' <;> simp at h ⊢ <;> nlinarith
    · intro m c hm
      simp only [mem_insert, mem_singleton, Sum.inr.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp [Ne.symm h]
    · intro m c hm
      simp only [mem_insert, mem_singleton, Sum.inr.injEq, Prod.mk.injEq] at hm
      fin_cases k <;> fin_cases k' <;> fin_cases m <;> cases b <;> cases b' <;> cases c <;>
        simp_all

theorem hface_single {z : Config n} (hz : Feasible z) (hp : ∀ i, 0 < (z i).2) (i : Fin n) :
    HFace (hX z) (hY z) (hW 0) (hH z) {.inl i} := by
  refine hface_of_center (fun k => (z i).1 k) ((z i).2 ^ 2) _ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_singleton, Sum.inl.injEq] at hj; subst hj; ring
  · intro j hj
    simp only [mem_singleton, Sum.inl.injEq] at hj
    have := apart_sq hz hj
    nlinarith [mul_pos (hp i) (hp j), hp i]
  · intro k b hk; simp at hk
  · intro k b _
    have := center_pos hz hp i k
    cases b <;> simp [this]

abbrev sL : Vx n := .inr (0, false)
abbrev sR : Vx n := .inr (0, true)
abbrev sB : Vx n := .inr (1, false)
abbrev sT : Vx n := .inr (1, true)

/-- The area of a triangle of centres. -/
def carea (z : Config n) (i j k : Fin n) : ℝ :=
  ((z j).1 0 - (z i).1 0) * ((z k).1 1 - (z i).1 1)
    - ((z j).1 1 - (z i).1 1) * ((z k).1 0 - (z i).1 0)

/-- The strict inequalities on positions which are used. -/
structure Placed (z : Config n) (D : Lift (Vx n)) : Prop where
  xL : ∀ v, v ≠ sL → D.x sL < D.x v
  xR : ∀ v, v ≠ sR → D.x v < D.x sR
  yB : ∀ v, v ≠ sB → D.y sB < D.y v
  yT : ∀ v, v ≠ sT → D.y v < D.y sT
  LB : ∀ v, v ≠ sL → v ≠ sB → 0 < D.area sL sB v
  BR : ∀ v, v ≠ sB → v ≠ sR → 0 < D.area sB sR v
  RT : ∀ v, v ≠ sR → v ≠ sT → 0 < D.area sR sT v
  TL : ∀ v, v ≠ sT → v ≠ sL → 0 < D.area sT sL v
  tl : ∀ i j k, (z i).1 1 < (z k).1 1 → (z k).1 0 < (z j).1 0 → 0 < carea z i j k →
    0 < D.area sL (.inl i) (.inl k) ∧ 0 < D.area (.inl i) (.inl j) (.inl k) ∧
      0 < D.area (.inl j) sT (.inl k)
  br : ∀ i j k, (z k).1 1 < (z j).1 1 → (z i).1 0 < (z k).1 0 → carea z i j k < 0 →
    0 < D.area (.inl i) sB (.inl k) ∧ 0 < D.area (.inl j) (.inl i) (.inl k) ∧
      0 < D.area sR (.inl j) (.inl k)

/-- A lift in which all contacts are edges. -/
structure Good (z : Config n) (D : Lift (Vx n)) : Prop where
  edge : ∀ p q, (CG z).Adj p q → D.Face {p, q}
  single : ∀ i, D.Face {.inl i}
  placed : Placed z D

theorem exists_good {z : Config n} (hz : Feasible z) (hp : ∀ i, 0 < (z i).2) :
    ∃ D, Good z D := by
  have c0 : ∀ v, ContinuousAt (fun e : ℝ => hW (n := n) e v) 0 := by
    rintro (i | s)
    · exact continuousAt_const
    · exact continuousAt_id
  have E : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ p q, (CG z).Adj p q → HFace (hX z) (hY z) (hW e) (hH z) {p, q} := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases h : (CG z).Adj p q
    · have := HFace.persist_pair (X := fun _ => hX z) (Y := fun _ => hY z) (W := hW)
        (H := fun _ => hH z) (p := p) (q := q) (fun v => continuousAt_const)
        (fun v => continuousAt_const) c0 (fun v => continuousAt_const) (hface_adj hz hp h) (by
          rcases p with i | ⟨k, b⟩ <;> rcases q with j | ⟨k', b'⟩
          · have h : Tan z i j := h
            have := h.sq
            have : 0 < ((z i).2 + (z j).2) ^ 2 := by have := hp i; have := hp j; positivity
            simp only [hX, hY, hW]
            nlinarith [sq_nonneg ((z i).1 0 * (z j).1 1 - (z i).1 1 * (z j).1 0)]
          · fin_cases k' <;> cases b' <;> simp [hX, hY, hW] <;>
              nlinarith [sq_nonneg ((z i).1 0), sq_nonneg ((z i).1 1)]
          · fin_cases k <;> cases b <;> simp [hX, hY, hW] <;>
              nlinarith [sq_nonneg ((z j).1 0), sq_nonneg ((z j).1 1)]
          · have h : k ≠ k' := h
            fin_cases k <;> fin_cases k' <;> first
              | exact absurd rfl h
              | (cases b <;> cases b' <;> simp [hX, hY, hW]))
      filter_upwards [this] with e he _ using he
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have S : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i, HFace (hX z) (hY z) (hW e) (hH z) {.inl i} :=
    eventually_all.2 fun i => HFace.persist_single (X := fun _ => hX z) (Y := fun _ => hY z) (W := hW)
      (H := fun _ => hH z) (fun v => continuousAt_const)
        (fun v => continuousAt_const) c0 (fun v => continuousAt_const) (hface_single hz hp i)
        (fun _ => rfl)
  have tl : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i j k, (z i).1 1 < (z k).1 1 → (z k).1 0 < (z j).1 0 →
      0 < (e * (z i).1 0 + 1) * (z k).1 1 - (z i).1 1 * (e * (z k).1 0 + 1) ∧
      0 < (1 - e * (z j).1 1) * ((z j).1 0 - (z k).1 0)
        - e * (z j).1 0 * ((z k).1 1 - (z j).1 1) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k => ?_
    by_cases h : (z i).1 1 < (z k).1 1 ∧ (z k).1 0 < (z j).1 0
    · have a : ContinuousAt (fun e : ℝ =>
        (e * (z i).1 0 + 1) * (z k).1 1 - (z i).1 1 * (e * (z k).1 0 + 1)) 0 := by fun_prop
      have b : ContinuousAt (fun e : ℝ => (1 - e * (z j).1 1) * ((z j).1 0 - (z k).1 0)
        - e * (z j).1 0 * ((z k).1 1 - (z j).1 1)) 0 := by fun_prop
      filter_upwards [a.eventually (lt_mem_nhds (a := 0) (by simpa using h.1)),
        b.eventually (lt_mem_nhds (a := 0) (by simpa using h.2))] with e h1 h2 _ _ using ⟨h1, h2⟩
    · exact Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ h
  have br : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i j k, (z k).1 1 < (z j).1 1 → (z i).1 0 < (z k).1 0 →
      0 < (1 + e * (z i).1 1) * ((z k).1 0 - (z i).1 0)
        - e * (z i).1 0 * ((z k).1 1 - (z i).1 1) ∧
      0 < (e * (z j).1 0 - 1) * (z k).1 1 - (z j).1 1 * (e * (z k).1 0 - 1) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k => ?_
    by_cases h : (z k).1 1 < (z j).1 1 ∧ (z i).1 0 < (z k).1 0
    · have a : ContinuousAt (fun e : ℝ => (1 + e * (z i).1 1) * ((z k).1 0 - (z i).1 0)
        - e * (z i).1 0 * ((z k).1 1 - (z i).1 1)) 0 := by fun_prop
      have b : ContinuousAt (fun e : ℝ =>
        (e * (z j).1 0 - 1) * (z k).1 1 - (z j).1 1 * (e * (z k).1 0 - 1)) 0 := by fun_prop
      filter_upwards [a.eventually (lt_mem_nhds (a := 0) (by simpa using h.2)),
        b.eventually (lt_mem_nhds (a := 0) (by simpa using h.1))] with e h1 h2 _ _ using ⟨h1, h2⟩
    · exact Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ h
  obtain ⟨e, ⟨⟨⟨⟨hE, hS⟩, htl⟩, hbr⟩, he0, he1⟩⟩ := ((((E.filter_mono nhdsWithin_le_nhds).and
    (S.filter_mono nhdsWithin_le_nhds)).and (tl.filter_mono nhdsWithin_le_nhds)).and
    (br.filter_mono nhdsWithin_le_nhds)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)) |>.exists
  have hWp : ∀ v : Vx n, 0 < hW e v := by
    rintro (i | s)
    · exact one_pos
    · exact he0
  obtain ⟨K, hK⟩ : ∃ K, K = 1 / e := ⟨_, rfl⟩
  have hK4 : 4 < K := by rw [hK, lt_div_iff₀ he0]; linarith
  have eK : e * K = 1 := by rw [hK]; field_simp
  refine ⟨Lift.ofH (hX z) (hY z) (hW e) (hH z), fun p q h => Lift.face_ofH hWp (hE p q h),
    fun i => Lift.face_ofH hWp (hS i), ?_⟩
  have cp := center_pos hz hp
  have X1 : ∀ i, (Lift.ofH (hX z) (hY z) (hW e) (hH z)).x (.inl i) = (z i).1 0 := fun i => by
    simp [Lift.ofH, hX, hW]
  have Y1 : ∀ i, (Lift.ofH (hX z) (hY z) (hW e) (hH z)).y (.inl i) = (z i).1 1 := fun i => by
    simp [Lift.ofH, hY, hW]
  have X2 : ∀ s, (Lift.ofH (hX z) (hY z) (hW e) (hH z)).x (.inr s) =
      if s.1 = 0 then (if s.2 then K else -K) else 0 := fun s => by
    obtain ⟨k, b⟩ := s
    fin_cases k <;> cases b <;> simp [Lift.ofH, hX, hW, hK, neg_div]
  have Y2 : ∀ s, (Lift.ofH (hX z) (hY z) (hW e) (hH z)).y (.inr s) =
      if s.1 = 0 then 0 else (if s.2 then K else -K) := fun s => by
    obtain ⟨k, b⟩ := s
    fin_cases k <;> cases b <;> simp [Lift.ofH, hY, hW, hK, neg_div]
  have K0 : 0 < K := by linarith
  constructor
  · rintro (i | ⟨k, b⟩) hv
    · rw [X1, X2]; have := cp i 0; simp; linarith
    · rw [X2, X2]; fin_cases k <;> cases b <;> simp at hv ⊢ <;> linarith
  · rintro (i | ⟨k, b⟩) hv
    · rw [X1, X2]; have := cp i 0; simp; linarith
    · rw [X2, X2]; fin_cases k <;> cases b <;> simp at hv ⊢ <;> linarith
  · rintro (i | ⟨k, b⟩) hv
    · rw [Y1, Y2]; have := cp i 1; simp; linarith
    · rw [Y2, Y2]; fin_cases k <;> cases b <;> simp at hv ⊢ <;> linarith
  · rintro (i | ⟨k, b⟩) hv
    · rw [Y1, Y2]; have := cp i 1; simp; linarith
    · rw [Y2, Y2]; fin_cases k <;> cases b <;> simp at hv ⊢ <;> linarith
  · rintro (i | ⟨k, b⟩) h1 h2 <;> unfold Lift.area
    · rw [X1, Y1, X2, X2, Y2, Y2]; have := cp i 0; have := cp i 1; simp; nlinarith
    · simp only [X2, Y2]; fin_cases k <;> cases b <;> simp at h1 h2 ⊢ <;> nlinarith
  · rintro (i | ⟨k, b⟩) h1 h2 <;> unfold Lift.area
    · rw [X1, Y1, X2, X2, Y2, Y2]; have := cp i 0; have := cp i 1; simp; nlinarith
    · simp only [X2, Y2]; fin_cases k <;> cases b <;> simp at h1 h2 ⊢ <;> nlinarith
  · rintro (i | ⟨k, b⟩) h1 h2 <;> unfold Lift.area
    · rw [X1, Y1, X2, X2, Y2, Y2]; have := cp i 0; have := cp i 1; simp; nlinarith
    · simp only [X2, Y2]; fin_cases k <;> cases b <;> simp at h1 h2 ⊢ <;> nlinarith
  · rintro (i | ⟨k, b⟩) h1 h2 <;> unfold Lift.area
    · rw [X1, Y1, X2, X2, Y2, Y2]; have := cp i 0; have := cp i 1; simp; nlinarith
    · simp only [X2, Y2]; fin_cases k <;> cases b <;> simp at h1 h2 ⊢ <;> nlinarith
  · intro i j k h1 h2 h3
    obtain ⟨a, b⟩ := htl i j k h1 h2
    unfold Lift.area
    simp only [X1, Y1, X2, Y2]
    refine ⟨?_, h3, ?_⟩
    · have := mul_pos K0 a; simp; linear_combination this - (- (z i).1 0 * (z k).1 1 + (z i).1 1 * (z k).1 0) * eK
    · have := mul_pos K0 b; simp; linear_combination this - ((z j).1 1 * ((z j).1 0 - (z k).1 0) + (z j).1 0 * ((z k).1 1 - (z j).1 1)) * eK
  · intro i j k h1 h2 h3
    obtain ⟨a, b⟩ := hbr i j k h1 h2
    unfold Lift.area
    simp only [X1, Y1, X2, Y2]
    refine ⟨?_, ?_, ?_⟩
    · have := mul_pos K0 a; simp; linear_combination this - (- (z i).1 1 * ((z k).1 0 - (z i).1 0) + (z i).1 0 * ((z k).1 1 - (z i).1 1)) * eK
    · unfold carea at h3; linarith
    · have := mul_pos K0 b; simp; linear_combination this - (- (z j).1 0 * (z k).1 1 + (z j).1 1 * (z k).1 0) * eK

theorem exists_good_generic {z : Config n} (hz : Feasible z) (hp : ∀ i, 0 < (z i).2) :
    ∃ D, Good z D ∧ D.Generic := by
  obtain ⟨D, hD⟩ := exists_good hz hp
  let m : Vx n → ℝ := fun v => (Fintype.equivFin (Vx n) v : ℕ)
  have hm : Function.Injective m := fun a b h => by
    simpa [m, Fin.val_inj] using h
  have hE : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ p q, (CG z).Adj p q → (D.shift m e).Face {p, q} := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases h : (CG z).Adj p q
    · have hne : D.x p ≠ D.x q ∨ D.y p ≠ D.y q := by
        by_contra hc
        push Not at hc
        have h0 := hD.edge p q h
        -- equal positions would give equal heights, but a disc is a face
        rcases p with i | s <;> rcases q with j | t
        · obtain ⟨a, b, c, h1, h2⟩ := hD.single i
          obtain ⟨a', b', c', h1', h2'⟩ := hD.single j
          have e1 := h1 (.inl i) (by simp); have e2 := h2 (.inl j) (by simpa using h.ne.symm)
          have e3 := h1' (.inl j) (by simp); have e4 := h2' (.inl i) (by simpa using h.ne)
          rw [← hc.1, ← hc.2] at e2 e3
          linarith
        all_goals
          have P := hD.placed
          have xL := P.xL; have xR := P.xR; have yB := P.yB; have yT := P.yT
        · obtain ⟨k, b⟩ := t
          fin_cases k <;> cases b
          · exact absurd hc.1 (xL (.inl i) (by simp)).ne'
          · exact absurd hc.1 (xR (.inl i) (by simp)).ne
          · exact absurd hc.2 (yB (.inl i) (by simp)).ne'
          · exact absurd hc.2 (yT (.inl i) (by simp)).ne
        · obtain ⟨k, b⟩ := s
          fin_cases k <;> cases b
          · exact absurd hc.1 (xL (.inl j) (by simp)).ne
          · exact absurd hc.1 (xR (.inl j) (by simp)).ne'
          · exact absurd hc.2 (yB (.inl j) (by simp)).ne
          · exact absurd hc.2 (yT (.inl j) (by simp)).ne'
        · obtain ⟨k, b⟩ := s
          fin_cases k <;> cases b
          · exact absurd hc.1 (xL _ h.ne.symm).ne
          · exact absurd hc.1 (xR _ h.ne.symm).ne'
          · exact absurd hc.2 (yB _ h.ne.symm).ne
          · exact absurd hc.2 (yT _ h.ne.symm).ne'
      filter_upwards [Lift.shift_pair m (hD.edge p q h) hne] with e he _ using he
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have hS : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i, (D.shift m e).Face {.inl i} :=
    eventually_all.2 fun i => Lift.shift_single m (hD.single i)
  have cx : ∀ v, ContinuousAt (fun e => (D.shift m e).x v) 0 := fun v => by
    simp only [Lift.shift]; fun_prop
  have cy : ∀ v, ContinuousAt (fun e => (D.shift m e).y v) 0 := fun v => by
    simp only [Lift.shift]; fun_prop
  have ca : ∀ p q r, ContinuousAt (fun e => (D.shift m e).area p q r) 0 := fun p q r => by
    simp only [Lift.shift, Lift.area]; fun_prop
  have ar : ∀ p q r, 0 < D.area p q r → ∀ᶠ e in 𝓝 (0 : ℝ), 0 < (D.shift m e).area p q r :=
    fun p q r h => (ca p q r).eventually (lt_mem_nhds (by simpa only [Lift.shift_zero] using h))
  have all : ∀ {P : Vx n → Prop} {Q : ℝ → Vx n → Prop}, (∀ v, P v → ∀ᶠ e in 𝓝 (0 : ℝ), Q e v) →
      ∀ᶠ e in 𝓝 (0 : ℝ), ∀ v, P v → Q e v := by
    intro P Q h
    refine eventually_all.2 fun v => ?_
    by_cases hv : P v
    · filter_upwards [h v hv] with e he _ using he
    · exact Eventually.of_forall fun _ h' => absurd h' hv
  have P := hD.placed
  have a1 := all (P := fun v => v ≠ sL) (Q := fun e v => (D.shift m e).x sL < (D.shift m e).x v)
    fun v hv => (cx _).eventually_lt (cx v) (by simpa only [Lift.shift_zero] using P.xL v hv)
  have a2 := all (P := fun v => v ≠ sR) (Q := fun e v => (D.shift m e).x v < (D.shift m e).x sR)
    fun v hv => (cx _).eventually_lt (cx _) (by simpa only [Lift.shift_zero] using P.xR v hv)
  have a3 := all (P := fun v => v ≠ sB) (Q := fun e v => (D.shift m e).y sB < (D.shift m e).y v)
    fun v hv => (cy _).eventually_lt (cy v) (by simpa only [Lift.shift_zero] using P.yB v hv)
  have a4 := all (P := fun v => v ≠ sT) (Q := fun e v => (D.shift m e).y v < (D.shift m e).y sT)
    fun v hv => (cy _).eventually_lt (cy _) (by simpa only [Lift.shift_zero] using P.yT v hv)
  have b1 := all (P := fun v => v ≠ sL ∧ v ≠ sB) (Q := fun e v => 0 < (D.shift m e).area sL sB v)
    fun v hv => ar _ _ _ (P.LB v hv.1 hv.2)
  have b2 := all (P := fun v => v ≠ sB ∧ v ≠ sR) (Q := fun e v => 0 < (D.shift m e).area sB sR v)
    fun v hv => ar _ _ _ (P.BR v hv.1 hv.2)
  have b3 := all (P := fun v => v ≠ sR ∧ v ≠ sT) (Q := fun e v => 0 < (D.shift m e).area sR sT v)
    fun v hv => ar _ _ _ (P.RT v hv.1 hv.2)
  have b4 := all (P := fun v => v ≠ sT ∧ v ≠ sL) (Q := fun e v => 0 < (D.shift m e).area sT sL v)
    fun v hv => ar _ _ _ (P.TL v hv.1 hv.2)
  have t1 : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i j k, (z i).1 1 < (z k).1 1 → (z k).1 0 < (z j).1 0 →
      0 < carea z i j k → 0 < (D.shift m e).area sL (.inl i) (.inl k) ∧
      0 < (D.shift m e).area (.inl i) (.inl j) (.inl k) ∧
      0 < (D.shift m e).area (.inl j) sT (.inl k) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k => ?_
    by_cases h : (z i).1 1 < (z k).1 1 ∧ (z k).1 0 < (z j).1 0 ∧ 0 < carea z i j k
    · obtain ⟨h1, h2, h3⟩ := P.tl i j k h.1 h.2.1 h.2.2
      filter_upwards [ar _ _ _ h1, ar _ _ _ h2, ar _ _ _ h3] with e g1 g2 g3 _ _ _
        using ⟨g1, g2, g3⟩
    · exact Eventually.of_forall fun _ h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  have t2 : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i j k, (z k).1 1 < (z j).1 1 → (z i).1 0 < (z k).1 0 →
      carea z i j k < 0 → 0 < (D.shift m e).area (.inl i) sB (.inl k) ∧
      0 < (D.shift m e).area (.inl j) (.inl i) (.inl k) ∧
      0 < (D.shift m e).area sR (.inl j) (.inl k) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k => ?_
    by_cases h : (z k).1 1 < (z j).1 1 ∧ (z i).1 0 < (z k).1 0 ∧ carea z i j k < 0
    · obtain ⟨h1, h2, h3⟩ := P.br i j k h.1 h.2.1 h.2.2
      filter_upwards [ar _ _ _ h1, ar _ _ _ h2, ar _ _ _ h3] with e g1 g2 g3 _ _ _
        using ⟨g1, g2, g3⟩
    · exact Eventually.of_forall fun _ h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  have pl : ∀ᶠ e in 𝓝 (0 : ℝ), Placed z (D.shift m e) := by
    filter_upwards [a1, a2, a3, a4, b1, b2, b3, b4, t1, t2] with e a1 a2 a3 a4 b1 b2 b3 b4 t1 t2
    exact ⟨a1, a2, a3, a4, fun v h h' => b1 v ⟨h, h'⟩, fun v h h' => b2 v ⟨h, h'⟩,
      fun v h h' => b3 v ⟨h, h'⟩, fun v h h' => b4 v ⟨h, h'⟩, t1, t2⟩
  obtain ⟨e, ⟨h1, h2, h3⟩, h4⟩ := (((hE.and (hS.and pl)).filter_mono nhdsWithin_le_nhds).and
    (Lift.shift_generic D hm)).exists
  exact ⟨D.shift m e, ⟨h1, h2, h3⟩, h4⟩

end Disks
