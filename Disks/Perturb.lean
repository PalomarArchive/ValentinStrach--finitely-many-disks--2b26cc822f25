/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Disks.Hull

/-! # Edges survive small perturbations, and general position can be reached -/

@[expose] public section


open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace Disks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A face of vectors `(X, Y, W)` with heights `H`; weight zero stands for a point at infinity. -/
def HFace (X Y W H : V → ℝ) (S : Finset V) : Prop :=
  ∃ a b c : ℝ, (∀ v ∈ S, a * X v + b * Y v + c * W v = H v) ∧
    ∀ v ∉ S, a * X v + b * Y v + c * W v < H v

theorem HFace.persist_pair {X Y W H : ℝ → V → ℝ} (hX : ∀ v, ContinuousAt (fun e => X e v) 0)
    (hY : ∀ v, ContinuousAt (fun e => Y e v) 0) (hW : ∀ v, ContinuousAt (fun e => W e v) 0)
    (hH : ∀ v, ContinuousAt (fun e => H e v) 0) {p q : V}
    (h : HFace (X 0) (Y 0) (W 0) (H 0) {p, q})
    (hi : (X 0 p ^ 2 + Y 0 p ^ 2 + W 0 p ^ 2) * (X 0 q ^ 2 + Y 0 q ^ 2 + W 0 q ^ 2)
      - (X 0 p * X 0 q + Y 0 p * Y 0 q + W 0 p * W 0 q) ^ 2 ≠ 0) :
    ∀ᶠ e in 𝓝 (0 : ℝ), HFace (X e) (Y e) (W e) (H e) {p, q} := by
  obtain ⟨a, b, c, hA, hA'⟩ := h
  let pp := fun e => X e p ^ 2 + Y e p ^ 2 + W e p ^ 2
  let qq := fun e => X e q ^ 2 + Y e q ^ 2 + W e q ^ 2
  let pq := fun e => X e p * X e q + Y e p * Y e q + W e p * W e q
  let D := fun e => pp e * qq e - pq e ^ 2
  let np := fun e => H e p - (a * X e p + b * Y e p + c * W e p)
  let nq := fun e => H e q - (a * X e q + b * Y e q + c * W e q)
  let s := fun e => (np e * qq e - nq e * pq e) / D e
  let t := fun e => (nq e * pp e - np e * pq e) / D e
  have cp := hX p; have cq := hX q; have dp := hY p; have dq := hY q
  have ep := hW p; have eq := hW q; have fp := hH p; have fq := hH q
  have cc : ∀ k : ℝ, ContinuousAt (fun _ : ℝ => k) 0 := fun k => continuousAt_const
  have cpp : ContinuousAt pp 0 := ((cp.pow 2).add (dp.pow 2)).add (ep.pow 2)
  have cqq : ContinuousAt qq 0 := ((cq.pow 2).add (dq.pow 2)).add (eq.pow 2)
  have cpq : ContinuousAt pq 0 := ((cp.mul cq).add (dp.mul dq)).add (ep.mul eq)
  have cnp : ContinuousAt np 0 :=
    fp.sub ((((cc a).mul cp).add ((cc b).mul dp)).add ((cc c).mul ep))
  have cnq : ContinuousAt nq 0 :=
    fq.sub ((((cc a).mul cq).add ((cc b).mul dq)).add ((cc c).mul eq))
  have cD : ContinuousAt D 0 := (cpp.mul cqq).sub (cpq.pow 2)
  have cs : ContinuousAt s 0 := ((cnp.mul cqq).sub (cnq.mul cpq)).div cD hi
  have ct : ContinuousAt t 0 := ((cnq.mul cpp).sub (cnp.mul cpq)).div cD hi
  have n0 : np 0 = 0 := by simp only [np]; rw [hA p (by simp)]; ring
  have m0 : nq 0 = 0 := by simp only [nq]; rw [hA q (by simp)]; ring
  have s0 : s 0 = 0 := by simp only [s, n0, m0]; simp
  have t0 : t 0 = 0 := by simp only [t, n0, m0]; simp
  have hD : ∀ᶠ e in 𝓝 (0 : ℝ), D e ≠ 0 := cD.eventually_ne hi
  have hv : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ v, v ∉ ({p, q} : Finset V) →
      (a + s e * X e p + t e * X e q) * X e v + (b + s e * Y e p + t e * Y e q) * Y e v
        + (c + s e * W e p + t e * W e q) * W e v < H e v := by
    refine eventually_all.2 fun v => ?_
    by_cases hv : v ∈ ({p, q} : Finset V)
    · exact Eventually.of_forall fun _ h => absurd hv h
    · have hXv := hX v; have hYv := hY v; have hWv := hW v
      have hc : ContinuousAt (fun e => (a + s e * X e p + t e * X e q) * X e v
        + (b + s e * Y e p + t e * Y e q) * Y e v
        + (c + s e * W e p + t e * W e q) * W e v) 0 :=
        (((((cc a).add (cs.mul cp)).add (ct.mul cq)).mul hXv).add
          ((((cc b).add (cs.mul dp)).add (ct.mul dq)).mul hYv)).add
          ((((cc c).add (cs.mul ep)).add (ct.mul eq)).mul hWv)
      have := hc.eventually_lt (hH v) (by simpa [s0, t0] using hA' v hv)
      filter_upwards [this] with e he _ using he
  filter_upwards [hD, hv] with e h1 h2
  refine ⟨_, _, _, fun v hv => ?_, h2⟩
  have es : s e * D e = np e * qq e - nq e * pq e := div_mul_cancel₀ _ h1
  have et : t e * D e = nq e * pp e - np e * pq e := div_mul_cancel₀ _ h1
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · have : s e * pp e + t e * pq e = np e := by
      apply mul_right_cancel₀ h1
      rw [add_mul, mul_right_comm, es, mul_right_comm, et]; simp only [D]; ring
    simp only [pp, pq, np] at this
    linear_combination this
  · have : s e * pq e + t e * qq e = nq e := by
      apply mul_right_cancel₀ h1
      rw [add_mul, mul_right_comm, es, mul_right_comm, et]; simp only [D]; ring
    simp only [qq, pq, nq] at this
    linear_combination this

theorem HFace.persist_single {X Y W H : ℝ → V → ℝ} (hX : ∀ v, ContinuousAt (fun e => X e v) 0)
    (hY : ∀ v, ContinuousAt (fun e => Y e v) 0) (hW : ∀ v, ContinuousAt (fun e => W e v) 0)
    (hH : ∀ v, ContinuousAt (fun e => H e v) 0) {p : V}
    (h : HFace (X 0) (Y 0) (W 0) (H 0) {p}) (hi : ∀ e, W e p = 1) :
    ∀ᶠ e in 𝓝 (0 : ℝ), HFace (X e) (Y e) (W e) (H e) {p} := by
  obtain ⟨a, b, c, hA, hA'⟩ := h
  let np := fun e => H e p - (a * X e p + b * Y e p + c * W e p)
  have cp := hX p; have dp := hY p; have ep := hW p; have fp := hH p
  have cn : ContinuousAt np 0 := by simp only [np]; fun_prop
  have n0 : np 0 = 0 := by simp only [np]; rw [hA p (by simp)]; ring
  have hv : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ v, v ∉ ({p} : Finset V) →
      a * X e v + b * Y e v + (c + np e) * W e v < H e v := by
    refine eventually_all.2 fun v => ?_
    by_cases hv : v ∈ ({p} : Finset V)
    · exact Eventually.of_forall fun _ h => absurd hv h
    · have hXv := hX v; have hYv := hY v; have hWv := hW v
      have hc : ContinuousAt (fun e => a * X e v + b * Y e v + (c + np e) * W e v) 0 := by fun_prop
      have := hc.eventually_lt (hH v) (by simpa [n0] using hA' v hv)
      filter_upwards [this] with e he _ using he
  filter_upwards [hv] with e h2
  refine ⟨_, _, _, fun v hv => ?_, h2⟩
  rw [mem_singleton] at hv; subst hv
  simp only [np, hi]; ring

namespace Lift

/-- Dehomogenisation. -/
noncomputable def ofH (X Y W H : V → ℝ) : Lift V :=
  ⟨fun v => X v / W v, fun v => Y v / W v, fun v => H v / W v⟩

theorem face_ofH {X Y W H : V → ℝ} (hW : ∀ v, 0 < W v) {S : Finset V} (h : HFace X Y W H S) :
    (ofH X Y W H).Face S := by
  obtain ⟨a, b, c, hA, hA'⟩ := h
  refine ⟨a, b, c, fun v hv => ?_, fun v hv => ?_⟩
  · have := (hW v).ne'
    simp only [ofH]; rw [← hA v hv]; field_simp
  · have h1 := hW v
    simp only [ofH]
    rw [lt_div_iff₀ h1]
    have := hA' v hv
    have e : (a * (X v / W v) + b * (Y v / W v) + c) * W v = a * X v + b * Y v + c * W v := by
      field_simp
    rwa [e]

/-- Moving the vertices along the moment curve. -/
def shift (D : Lift V) (m : V → ℝ) (e : ℝ) : Lift V :=
  ⟨fun v => D.x v + e * m v, fun v => D.y v + e * m v ^ 2, fun v => D.h v + e * m v ^ 3⟩

theorem shift_zero (D : Lift V) (m : V → ℝ) : D.shift m 0 = D := by simp [shift]

theorem shift_pair {D : Lift V} (m : V → ℝ) {p q : V} (h : D.Face {p, q})
    (hpq : D.x p ≠ D.x q ∨ D.y p ≠ D.y q) :
    ∀ᶠ e in 𝓝 (0 : ℝ), (D.shift m e).Face {p, q} := by
  have := HFace.persist_pair (X := fun e v => D.x v + e * m v) (Y := fun e v => D.y v + e * m v ^ 2)
    (W := fun _ _ => 1) (H := fun e v => D.h v + e * m v ^ 3) (p := p) (q := q)
    (fun v => by fun_prop) (fun v => by fun_prop) (fun v => by fun_prop) (fun v => by fun_prop)
    (by simpa [HFace, Face] using h) (by
      have : 0 < (D.x p - D.x q) ^ 2 + (D.y p - D.y q) ^ 2 := by
        rcases hpq with h | h
        · have := sub_ne_zero.2 h; positivity
        · have := sub_ne_zero.2 h; positivity
      simp only [zero_mul, add_zero]
      nlinarith [sq_nonneg (D.x p * D.y q - D.y p * D.x q)])
  filter_upwards [this] with e he
  simpa [HFace, Face, shift] using he

theorem shift_single {D : Lift V} (m : V → ℝ) {p : V} (h : D.Face {p}) :
    ∀ᶠ e in 𝓝 (0 : ℝ), (D.shift m e).Face {p} := by
  have := HFace.persist_single (X := fun e v => D.x v + e * m v)
    (Y := fun e v => D.y v + e * m v ^ 2)
    (W := fun _ _ => 1) (H := fun e v => D.h v + e * m v ^ 3) (p := p)
    (fun v => by fun_prop) (fun v => by fun_prop) (fun v => by fun_prop) (fun v => by fun_prop)
    (by simpa [HFace, Face] using h) (fun _ => rfl)
  filter_upwards [this] with e he
  simpa [HFace, Face, shift] using he

open Polynomial in
/-- A cubic with a nonzero leading coefficient does not vanish just after zero. -/
theorem cubic_ne {f : ℝ → ℝ} {a b c d : ℝ} (hf : ∀ e, f e = a * e ^ 3 + b * e ^ 2 + c * e + d)
    (h : a ≠ 0 ∨ (a = 0 ∧ b ≠ 0) ∨ (a = 0 ∧ b = 0 ∧ c ≠ 0)) : ∀ᶠ e in 𝓝[>] (0 : ℝ), f e ≠ 0 := by
  let P : ℝ[X] := C a * X ^ 3 + C b * X ^ 2 + C c * X + C d
  have hP : P ≠ 0 := by
    intro h0
    clear hf
    have c3 : P.coeff 3 = a := by simp [P, coeff_X, coeff_C]
    have c2 : P.coeff 2 = b := by simp [P, coeff_X, coeff_C]
    have c1 : P.coeff 1 = c := by simp [P, coeff_X, coeff_C]
    rw [h0, coeff_zero] at c1 c2 c3
    rcases h with h | ⟨-, h⟩ | ⟨-, -, h⟩
    · exact h c3.symm
    · exact h c2.symm
    · exact h c1.symm
  have hfin : (P.rootSet ℝ \ {0}).Finite := (P.rootSet_finite ℝ).subset Set.sdiff_subset
  have := hfin.isClosed.isOpen_compl.mem_nhds (show (0 : ℝ) ∈ (P.rootSet ℝ \ {0})ᶜ by simp)
  filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with e he he0 h0
  refine he ⟨?_, ne_of_gt he0⟩
  rw [mem_rootSet]
  exact ⟨hP, by simpa [P] using (hf e).symm.trans h0⟩

theorem shift_generic (D : Lift V) {m : V → ℝ} (hm : Function.Injective m) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), (D.shift m e).Generic := by
  have ne : ∀ {p q}, p ≠ q → m q - m p ≠ 0 := fun h => sub_ne_zero.2 fun h' => h (hm h').symm
  have h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ p q, p ≠ q → (D.shift m e).x p - (D.shift m e).x q ≠ 0 := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases hpq : p = q
    · exact Eventually.of_forall fun _ h => absurd hpq h
    · have := cubic_ne (f := fun e => (D.shift m e).x p - (D.shift m e).x q) (a := 0) (b := 0)
        (c := m p - m q) (d := D.x p - D.x q) (fun e => by simp only [shift]; ring)
        (Or.inr (Or.inr ⟨rfl, rfl, ne (Ne.symm hpq)⟩))
      filter_upwards [this] with e he _ using he
  have h2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ p q r, p ≠ q → p ≠ r → q ≠ r →
      (D.shift m e).area p q r ≠ 0 := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => eventually_all.2 fun r => ?_
    by_cases h : p ≠ q ∧ p ≠ r ∧ q ≠ r
    · obtain ⟨h1, h2, h3⟩ := h
      have := cubic_ne (f := fun e => (D.shift m e).area p q r) (a := 0)
        (b := (m q - m p) * (m r - m p) * (m r - m q))
        (c := (D.x q - D.x p) * (m r ^ 2 - m p ^ 2) + (m q - m p) * (D.y r - D.y p)
          - (D.y q - D.y p) * (m r - m p) - (m q ^ 2 - m p ^ 2) * (D.x r - D.x p))
        (d := D.area p q r) (fun e => by simp only [shift, area]; ring)
        (Or.inr (Or.inl ⟨rfl, mul_ne_zero (mul_ne_zero (ne h1) (ne h2)) (ne h3)⟩))
      filter_upwards [this] with e he _ _ _ using he
    · exact Eventually.of_forall fun _ a b c => absurd ⟨a, b, c⟩ h
  have h3 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ p q r s, p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
      (D.shift m e).vol p q r s ≠ 0 := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => eventually_all.2 fun r =>
      eventually_all.2 fun s => ?_
    by_cases h : p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      let det := fun (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) =>
        a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)
      have := cubic_ne (f := fun e => (D.shift m e).vol p q r s)
        (a := (m q - m p) * (m r - m p) * (m s - m p) * ((m r - m q) * (m s - m q) * (m s - m r)))
        (b := det (D.x q - D.x p) (m q ^ 2 - m p ^ 2) (m q ^ 3 - m p ^ 3)
            (D.x r - D.x p) (m r ^ 2 - m p ^ 2) (m r ^ 3 - m p ^ 3)
            (D.x s - D.x p) (m s ^ 2 - m p ^ 2) (m s ^ 3 - m p ^ 3)
          + det (m q - m p) (D.y q - D.y p) (m q ^ 3 - m p ^ 3)
            (m r - m p) (D.y r - D.y p) (m r ^ 3 - m p ^ 3)
            (m s - m p) (D.y s - D.y p) (m s ^ 3 - m p ^ 3)
          + det (m q - m p) (m q ^ 2 - m p ^ 2) (D.h q - D.h p)
            (m r - m p) (m r ^ 2 - m p ^ 2) (D.h r - D.h p)
            (m s - m p) (m s ^ 2 - m p ^ 2) (D.h s - D.h p))
        (c := det (D.x q - D.x p) (D.y q - D.y p) (m q ^ 3 - m p ^ 3)
            (D.x r - D.x p) (D.y r - D.y p) (m r ^ 3 - m p ^ 3)
            (D.x s - D.x p) (D.y s - D.y p) (m s ^ 3 - m p ^ 3)
          + det (m q - m p) (D.y q - D.y p) (D.h q - D.h p)
            (m r - m p) (D.y r - D.y p) (D.h r - D.h p)
            (m s - m p) (D.y s - D.y p) (D.h s - D.h p)
          + det (D.x q - D.x p) (m q ^ 2 - m p ^ 2) (D.h q - D.h p)
            (D.x r - D.x p) (m r ^ 2 - m p ^ 2) (D.h r - D.h p)
            (D.x s - D.x p) (m s ^ 2 - m p ^ 2) (D.h s - D.h p))
        (d := D.vol p q r s) (fun e => by simp only [shift, vol, det]; ring)
        (Or.inl (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne h1) (ne h2)) (ne h3))
          (mul_ne_zero (mul_ne_zero (ne h4) (ne h5)) (ne h6))))
      filter_upwards [this] with e he _ _ _ _ _ _ using he
    · exact Eventually.of_forall fun _ a b c d e f => absurd ⟨a, b, c, d, e, f⟩ h
  filter_upwards [h1, h2, h3] with e g1 g2 g3
  exact ⟨fun p q h => by_contra fun hpq => g1 p q hpq (sub_eq_zero.2 h), g2, g3⟩

end Lift

end Disks
