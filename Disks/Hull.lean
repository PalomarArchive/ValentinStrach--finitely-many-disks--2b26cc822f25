/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Faces of a lifted point set (regular triangulations)

Each vertex has a position `(x, y)` and a height `h`. A finite set `S` of vertices is a *face* if some
affine function equals `h` on `S` and is less than `h` at all other vertices.
-/

@[expose] public section


open Finset

set_option linter.unusedSectionVars false

namespace Disks

/-- Positions and heights of the vertices. -/
structure Lift (V : Type*) where
  x : V → ℝ
  y : V → ℝ
  h : V → ℝ

namespace Lift

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Lift V)

/-- `S` spans a lower face of the lifted points. -/
def Face (S : Finset V) : Prop :=
  ∃ a b c : ℝ, (∀ v ∈ S, a * D.x v + b * D.y v + c = D.h v) ∧
    ∀ v ∉ S, a * D.x v + b * D.y v + c < D.h v

/-- Twice the signed area of the triangle `p q r`. -/
def area (p q r : V) : ℝ :=
  (D.x q - D.x p) * (D.y r - D.y p) - (D.y q - D.y p) * (D.x r - D.x p)

/-- Volume of the lifted tetrahedron. -/
def vol (p q r s : V) : ℝ :=
  (D.x q - D.x p) * ((D.y r - D.y p) * (D.h s - D.h p) - (D.h r - D.h p) * (D.y s - D.y p))
  - (D.y q - D.y p) * ((D.x r - D.x p) * (D.h s - D.h p) - (D.h r - D.h p) * (D.x s - D.x p))
  + (D.h q - D.h p) * ((D.x r - D.x p) * (D.y s - D.y p) - (D.y r - D.y p) * (D.x s - D.x p))

/-- General position. -/
structure Generic : Prop where
  x_inj : Function.Injective D.x
  area_ne : ∀ p q r, p ≠ q → p ≠ r → q ≠ r → D.area p q r ≠ 0
  vol_ne : ∀ p q r s, p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s → D.vol p q r s ≠ 0

variable {D}

theorem area_rot (p q r : V) : D.area q r p = D.area p q r := by unfold area; ring
theorem area_swap (p q r : V) : D.area q p r = - D.area p q r := by unfold area; ring

/-- Two faces with a common point: a vertex used with a positive weight belongs to both. -/
theorem face_common {S S' : Finset V} (hS : D.Face S) (hS' : D.Face S') {m k : ℕ}
    {e : Fin m → V} {f : Fin k → V} {u : Fin m → ℝ} {w : Fin k → ℝ}
    (he : ∀ i, e i ∈ S) (hf : ∀ i, f i ∈ S') (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, u i = ∑ i, w i) (hx : ∑ i, u i * D.x (e i) = ∑ i, w i * D.x (f i))
    (hy : ∑ i, u i * D.y (e i) = ∑ i, w i * D.y (f i)) (i : Fin m) (hi : 0 < u i) : e i ∈ S' := by
  obtain ⟨a, b, c, hA, hA'⟩ := hS
  obtain ⟨a', b', c', hB, hB'⟩ := hS'
  have le' : ∀ v, a' * D.x v + b' * D.y v + c' ≤ D.h v := fun v => by
    by_cases h : v ∈ S'
    · exact (hB v h).le
    · exact (hB' v h).le
  have le : ∀ v, a * D.x v + b * D.y v + c ≤ D.h v := fun v => by
    by_cases h : v ∈ S
    · exact (hA v h).le
    · exact (hA' v h).le
  have key : ∀ (a b c : ℝ) {l : ℕ} (u : Fin l → ℝ) (e : Fin l → V),
      ∑ i, u i * (a * D.x (e i) + b * D.y (e i) + c)
        = a * ∑ i, u i * D.x (e i) + b * ∑ i, u i * D.y (e i) + c * ∑ i, u i := by
    intro a b c l u e
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e1 : ∑ i, u i * D.h (e i) = ∑ i, w i * (a * D.x (f i) + b * D.y (f i) + c) := by
    rw [key, ← h1, ← hx, ← hy, ← key]
    exact sum_congr rfl fun i _ => by rw [hA _ (he i)]
  have e2 : ∑ i, w i * D.h (f i) = ∑ i, u i * (a' * D.x (e i) + b' * D.y (e i) + c') := by
    rw [key, h1, hx, hy, ← key]
    exact sum_congr rfl fun i _ => by rw [hB _ (hf i)]
  have l1 : ∑ i, w i * (a * D.x (f i) + b * D.y (f i) + c) ≤ ∑ i, w i * D.h (f i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le _) (hw i)
  by_contra hc
  have l2 : ∑ i, u i * (a' * D.x (e i) + b' * D.y (e i) + c') < ∑ i, u i * D.h (e i) :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (le' _) (hu j))
      ⟨i, mem_univ i, mul_lt_mul_of_pos_left (hB' _ hc) hi⟩
  linarith

/-- A vertex which is a face is not in the triangle of a face, unless it is one of its vertices. -/
theorem vertex_not_mem {S : Finset V} (hS : D.Face S) {v p q r : V} (hv : D.Face {v})
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hvS : v ∉ S) {α β γ : ℝ} (h0 : 0 ≤ α) (h1 : 0 ≤ β)
    (h2 : 0 ≤ γ) (hs : α + β + γ = 1) (hx : α * D.x p + β * D.x q + γ * D.x r = D.x v)
    (hy : α * D.y p + β * D.y q + γ * D.y r = D.y v) : False := by
  refine hvS (face_common (e := ![v]) (u := ![1]) (f := ![p, q, r]) (w := ![α, β, γ]) hv hS
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ 0 ?_)
  · simp
  · intro i; fin_cases i <;> assumption
  · simp
  · intro i; fin_cases i <;> assumption
  · simp [Fin.sum_univ_three, hs]
  · simp [Fin.sum_univ_three, hx]
  · simp [Fin.sum_univ_three, hy]
  · simp

/-- Two edges with no common vertex do not cross. -/
theorem no_cross {p q u v : V} (h : D.Face {p, q}) (h' : D.Face {u, v})
    (hpu : p ≠ u) (hpv : p ≠ v) (hqu : q ≠ u) (hqv : q ≠ v) {s t : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (hx : (1 - s) * D.x p + s * D.x q = (1 - t) * D.x u + t * D.x v)
    (hy : (1 - s) * D.y p + s * D.y q = (1 - t) * D.y u + t * D.y v) : False := by
  have := fun i hi => face_common (e := ![p, q]) (u := ![1 - s, s]) (f := ![u, v])
    (w := ![1 - t, t]) h h' (by intro i; fin_cases i <;> simp) (by intro i; fin_cases i <;> simp)
    (by intro i; fin_cases i <;> simp [s0, s1]) (by intro i; fin_cases i <;> simp [t0, t1])
    (by simp) (by simpa using hx) (by simpa using hy) i hi
  rcases s0.lt_or_eq with hs | hs
  · have := this 1 (by simpa using hs)
    simp [hqu, hqv] at this
  · have := this 0 (by simp [← hs])
    simp [hpu, hpv] at this

/-- Four lifted points on one plane have volume zero. -/
theorem vol_eq_zero {p q r s : V} {a b c : ℝ} (hp : a * D.x p + b * D.y p + c = D.h p)
    (hq : a * D.x q + b * D.y q + c = D.h q) (hr : a * D.x r + b * D.y r + c = D.h r)
    (hs : a * D.x s + b * D.y s + c = D.h s) : D.vol p q r s = 0 := by
  unfold vol
  rw [← hp, ← hq, ← hr, ← hs]; ring

theorem area_self_left (p q : V) : D.area p q p = 0 := by unfold area; ring
theorem area_self_right (p q : V) : D.area p q q = 0 := by unfold area; ring

/-- Gift wrapping: an edge with some vertex on its left lies on a triangular face on its left. -/
theorem exists_left (hG : D.Generic) {p q : V} (h : D.Face {p, q}) (hpq : p ≠ q)
    (hl : ∃ r, 0 < D.area p q r) : ∃ r, 0 < D.area p q r ∧ D.Face {p, q, r} := by
  obtain ⟨a, b, c, hA, hA'⟩ := h
  obtain ⟨r, hr, hmin⟩ := (univ.filter fun v => 0 < D.area p q v).exists_min_image
    (fun v => (D.h v - (a * D.x v + b * D.y v + c)) / D.area p q v)
    (by obtain ⟨r, hr⟩ := hl; exact ⟨r, by simpa using hr⟩)
  simp only [mem_filter, mem_univ, true_and] at hr hmin
  have hrp : r ≠ p := by rintro rfl; rw [area_self_left] at hr; exact lt_irrefl _ hr
  have hrq : r ≠ q := by rintro rfl; rw [area_self_right] at hr; exact lt_irrefl _ hr
  have hAr := hA' r (by simp [hrp, hrq])
  have hAp := hA p (by simp)
  have hAq := hA q (by simp)
  obtain ⟨s, hs⟩ : ∃ s, s = (D.h r - (a * D.x r + b * D.y r + c)) / D.area p q r := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact div_pos (by linarith) hr
  have form : ∀ v, (a - s * (D.y q - D.y p)) * D.x v + (b + s * (D.x q - D.x p)) * D.y v
      + (c + s * (-(D.x q - D.x p) * D.y p + (D.y q - D.y p) * D.x p))
      = a * D.x v + b * D.y v + c + s * D.area p q v := by
    intro v; unfold area; ring
  have er : a * D.x r + b * D.y r + c + s * D.area p q r = D.h r := by
    rw [hs, div_mul_cancel₀ _ hr.ne']; ring
  refine ⟨r, hr, _, _, _, fun v hv => (form v).trans ?_, fun v hv => (form v).trans_lt ?_⟩
  · simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · rw [area_self_left]; linarith
    · rw [area_self_right]; linarith
    · exact er
  · simp only [mem_insert, mem_singleton, not_or] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    have hlt := hA' v (by simp [h1, h2])
    rcases lt_or_gt_of_ne (hG.area_ne p q v hpq (Ne.symm h1) (Ne.symm h2)) with hv | hv
    · nlinarith
    · have := hmin v hv
      rw [← hs, le_div_iff₀ hv] at this
      refine lt_of_le_of_ne (by linarith) fun e => ?_
      refine hG.vol_ne p q r v hpq (Ne.symm hrp) (Ne.symm h1) (Ne.symm hrq) (Ne.symm h2)
        (Ne.symm h3) (vol_eq_zero ((form p).trans ?_) ((form q).trans ?_) ((form r).trans er)
          ((form v).trans e))
      · rw [area_self_left]; linarith
      · rw [area_self_right]; linarith

/-- An edge of a triangular face is a face. -/
theorem face_edge {p q r : V} (h : D.Face {p, q, r}) (ha : D.area q r p ≠ 0) :
    D.Face {q, r} := by
  obtain ⟨a, b, c, hA, hA'⟩ := h
  have hpq : p ≠ q := by rintro rfl; exact ha (area_self_left _ _)
  have hpr : p ≠ r := by rintro rfl; exact ha (area_self_right _ _)
  set k := D.area q r p with hk
  have hev : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ v, v ∉ ({p, q, r} : Finset V) →
      a * D.x v + b * D.y v + c - e * (k * D.area q r v) < D.h v := by
    refine Filter.eventually_all.2 fun v => ?_
    by_cases hv : v ∈ ({p, q, r} : Finset V)
    · exact Filter.Eventually.of_forall fun _ h => absurd hv h
    · have hc : ContinuousAt (fun e : ℝ =>
          a * D.x v + b * D.y v + c - e * (k * D.area q r v)) 0 := by fun_prop
      have := hc.eventually_lt (continuousAt_const (y := D.h v)) (by simpa using hA' v hv)
      filter_upwards [nhdsWithin_le_nhds this] with e he _ using he
  obtain ⟨e, he, he0⟩ := (hev.and self_mem_nhdsWithin).exists
  have he0 : 0 < e := he0
  have form : ∀ v, (a + e * k * (D.y r - D.y q)) * D.x v + (b - e * k * (D.x r - D.x q)) * D.y v
      + (c + e * k * ((D.x r - D.x q) * D.y q - (D.y r - D.y q) * D.x q))
      = a * D.x v + b * D.y v + c - e * (k * D.area q r v) := by
    intro v; unfold area; ring
  refine ⟨_, _, _, fun v hv => (form v).trans ?_, fun v hv => (form v).trans_lt ?_⟩
  · have := hA v (by simp only [mem_insert, mem_singleton] at hv ⊢; tauto)
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · rw [area_self_left]; linarith
    · rw [area_self_right]; linarith
  · by_cases hvp : v = p
    · subst hvp
      have := hA v (by simp)
      rw [← hk]
      have : 0 < k * k := mul_self_pos.2 ha
      nlinarith [mul_pos he0 this]
    · exact he v (by simp only [mem_insert, mem_singleton] at hv ⊢; tauto)

/-- The triangular face on the left of an edge is unique. -/
theorem left_unique {p q r r' : V} (h : D.Face {p, q, r}) (h' : D.Face {p, q, r'})
    (hr : 0 < D.area p q r) (hr' : 0 < D.area p q r') : r = r' := by
  by_contra hne
  have ne : ∀ {s}, 0 < D.area p q s → s ≠ p ∧ s ≠ q := by
    intro s hs
    constructor
    · rintro rfl; rw [area_self_left] at hs; exact lt_irrefl _ hs
    · rintro rfl; rw [area_self_right] at hs; exact lt_irrefl _ hs
  obtain ⟨a, b, c, hA, hA'⟩ := h
  obtain ⟨a', b', c', hB, hB'⟩ := h'
  have p1 := hA p (by simp); have q1 := hA q (by simp); have r1 := hA r (by simp)
  have p2 := hB p (by simp); have q2 := hB q (by simp); have r2 := hB r' (by simp)
  have l1 := hA' r' (by simp [(ne hr').1, (ne hr').2, Ne.symm hne])
  have l2 := hB' r (by simp [(ne hr).1, (ne hr).2, hne])
  have e : ((a - a') * D.x r + (b - b') * D.y r + (c - c')) * D.area p q r'
      = ((a - a') * D.x r' + (b - b') * D.y r' + (c - c')) * D.area p q r := by
    have hp : (a - a') * D.x p + (b - b') * D.y p + (c - c') = 0 := by linarith
    have hq : (a - a') * D.x q + (b - b') * D.y q + (c - c') = 0 := by linarith
    have hc : c - c' = -((a - a') * D.x p + (b - b') * D.y p) := by linarith
    rw [hc] at hq ⊢
    unfold area
    linear_combination ((D.x r - D.x p) * (D.y r' - D.y p) - (D.x r' - D.x p) * (D.y r - D.y p)) * hq
  have a1 : 0 < (a - a') * D.x r + (b - b') * D.y r + (c - c') := by linarith
  have a2 : (a - a') * D.x r' + (b - b') * D.y r' + (c - c') < 0 := by linarith
  nlinarith [mul_pos a1 hr', mul_neg_of_neg_of_pos a2 hr]

end Lift

end Disks
