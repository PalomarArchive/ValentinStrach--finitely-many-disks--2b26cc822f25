/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Disks.Hull

/-! # Turning around a vertex, and the number of triangular faces -/

@[expose] public section


open Finset

set_option linter.unusedSectionVars false

namespace Disks.Lift

variable {V : Type*} [Fintype V] [DecidableEq V] {D : Lift V}

/-- The edges at `v` which can be reached by turning around `v` are all the edges at `v`. -/
theorem turn (hG : D.Generic) {v u : V} {S : Finset V} (hS : S.Nonempty) (hv : v ∉ S)
    (hn : ∀ s ∈ S, ∃ r ∈ S, 0 < D.area v s r ∧ D.Face {v, s, r}) (hu : u ≠ v)
    (hf : D.Face {v, u}) : u ∈ S := by
  by_contra huS
  let c : V → ℝ := fun s => D.area v u s
  let m : V → ℝ := fun s => ((D.x u - D.x v) * (D.x s - D.x v)
    + (D.y u - D.y v) * (D.y s - D.y v)) / c s
  have hd : 0 < (D.x u - D.x v) ^ 2 + (D.y u - D.y v) ^ 2 := by
    have : D.x u - D.x v ≠ 0 := sub_ne_zero.2 fun h => hu (hG.x_inj h)
    positivity
  have hc : ∀ s ∈ S, c s ≠ 0 := fun s hs =>
    hG.area_ne _ _ _ hu.symm (by rintro rfl; exact hv hs) (by rintro rfl; exact huS hs)
  have id : ∀ s r, ((D.x u - D.x v) ^ 2 + (D.y u - D.y v) ^ 2) * D.area v s r =
      ((D.x u - D.x v) * (D.x s - D.x v) + (D.y u - D.y v) * (D.y s - D.y v)) * c r
      - ((D.x u - D.x v) * (D.x r - D.x v) + (D.y u - D.y v) * (D.y r - D.y v)) * c s := by
    intro s r; simp only [c, area]; ring
  have dec : ∀ s ∈ S, ∀ r ∈ S, 0 < D.area v s r → 0 < c s * c r → m r < m s := by
    intro s hs r hr ha hp
    have h1 := mul_pos hd ha
    rw [id] at h1
    have : m s - m r = (((D.x u - D.x v) * (D.x s - D.x v) + (D.y u - D.y v) * (D.y s - D.y v)) * c r
      - ((D.x u - D.x v) * (D.x r - D.x v) + (D.y u - D.y v) * (D.y r - D.y v)) * c s)
      / (c s * c r) := by
      simp only [m]; field_simp [hc s hs, hc r hr]
    have := this ▸ div_pos h1 hp
    linarith
  -- some element of `S` is on the right of `v u`
  have hR : ∃ s ∈ S, c s < 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨s, hs, hmin⟩ := S.exists_min_image m hS
    obtain ⟨r, hr, ha, -⟩ := hn s hs
    have p1 := lt_of_le_of_ne (hno s hs) (hc s hs).symm
    have p2 := lt_of_le_of_ne (hno r hr) (hc r hr).symm
    exact absurd (dec s hs r hr ha (mul_pos p1 p2)) (not_lt.2 (hmin r hr))
  obtain ⟨s, hs, hmin⟩ := (S.filter fun s => c s < 0).exists_min_image m
    (by obtain ⟨s, h, h'⟩ := hR; exact ⟨s, by simp [h, h']⟩)
  simp only [mem_filter, and_imp] at hs hmin
  obtain ⟨r, hr, ha, hF⟩ := hn s hs.1
  have hrl : 0 < c r := by
    refine lt_of_le_of_ne ?_ (hc r hr).symm
    by_contra hneg
    push Not at hneg
    exact absurd (dec s hs.1 r hr ha (mul_pos_of_neg_of_neg hs.2 hneg)) (not_lt.2 (hmin r hr hneg))
  -- `u` is in the cone of `s` and `r`
  have hsl : 0 < - c s := by linarith [hs.2]
  set α := c r / D.area v s r with hα
  set β := - c s / D.area v s r with hβ
  have a0 : 0 < α := div_pos hrl ha
  have b0 : 0 < β := div_pos hsl ha
  have ex : D.x u - D.x v = α * (D.x s - D.x v) + β * (D.x r - D.x v) := by
    rw [hα, hβ]; field_simp; simp only [c, area]; ring
  have ey : D.y u - D.y v = α * (D.y s - D.y v) + β * (D.y r - D.y v) := by
    rw [hα, hβ]; field_simp; simp only [c, area]; ring
  set η := 1 / (1 + α + β) with hη
  have e0 : 0 < η := by positivity
  have e1 : η * (1 + α + β) = 1 := by rw [hη]; field_simp
  have := face_common (e := ![v, u]) (u := ![1 - η, η]) (f := ![v, s, r])
    (w := ![1 - η * (α + β), η * α, η * β]) hf hF
    (by intro i; fin_cases i <;> simp) (by intro i; fin_cases i <;> simp)
    (by intro i; fin_cases i
        · change 0 ≤ 1 - η; nlinarith [mul_pos e0 a0, mul_pos e0 b0]
        · exact e0.le)
    (by intro i; fin_cases i
        · change 0 ≤ 1 - η * (α + β); nlinarith
        · exact (mul_pos e0 a0).le
        · exact (mul_pos e0 b0).le)
    (by simp [Fin.sum_univ_three]; ring)
    (by simp [Fin.sum_univ_three]; linear_combination η * ex)
    (by simp [Fin.sum_univ_three]; linear_combination η * ey) 1 (by exact e0)
  simp only [Matrix.cons_val_one, mem_insert, mem_singleton] at this
  change u = v ∨ u = s ∨ u = r at this
  rcases this with rfl | rfl | rfl
  · exact hu rfl
  · exact huS hs.1
  · exact huS hr

/-- A set of three vertices, sorted by abscissa. -/
theorem sorted (hG : D.Generic) {S : Finset V} (h : S.card = 3) :
    ∃ p v q, S = {p, v, q} ∧ D.x p < D.x v ∧ D.x v < D.x q := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 h
  have h1 : D.x a ≠ D.x b := fun h => hab (hG.x_inj h)
  have h2 : D.x a ≠ D.x c := fun h => hac (hG.x_inj h)
  have h3 : D.x b ≠ D.x c := fun h => hbc (hG.x_inj h)
  rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne h3 with h3 | h3
  · exact ⟨a, b, c, rfl, h1, h3⟩
  · exact ⟨a, c, b, by ext; simp; tauto, h2, h3⟩
  · linarith
  · exact ⟨c, a, b, by ext; simp; tauto, h2, h1⟩
  · exact ⟨b, a, c, by ext; simp; tauto, h1, h2⟩
  · linarith
  · exact ⟨b, c, a, by ext; simp; tauto, h3, h2⟩
  · exact ⟨c, b, a, by ext; simp; tauto, h3, h1⟩

/-- Two triangular faces with the same middle vertex, on the same side of it, are equal. -/
theorem same_middle {p v q p' q' : V} (h : D.Face {p, v, q}) (h' : D.Face {p', v, q'})
    (h1 : D.x p < D.x v) (h2 : D.x v < D.x q) (h1' : D.x p' < D.x v) (h2' : D.x v < D.x q')
    (hs : 0 < D.area p q v * D.area p' q' v) : ({p, v, q} : Finset V) ⊆ {p', v, q'} := by
  -- height of the opposite edge above `v`
  set t := (D.x v - D.x p) / (D.x q - D.x p) with ht
  set t' := (D.x v - D.x p') / (D.x q' - D.x p') with ht'
  have w : 0 < D.x q - D.x p := by linarith
  have w' : 0 < D.x q' - D.x p' := by linarith
  have t0 : 0 < t := div_pos (by linarith) w
  have t0' : 0 < t' := div_pos (by linarith) w'
  have t1 : t < 1 := (div_lt_one w).2 (by linarith)
  have t1' : t' < 1 := (div_lt_one w').2 (by linarith)
  have ex : (1 - t) * D.x p + t * D.x q = D.x v := by rw [ht]; field_simp; ring
  have ex' : (1 - t') * D.x p' + t' * D.x q' = D.x v := by rw [ht']; field_simp; ring
  set A := (1 - t) * D.y p + t * D.y q - D.y v with hA
  set A' := (1 - t') * D.y p' + t' * D.y q' - D.y v with hA'
  have eA : D.area p q v = - (A * (D.x q - D.x p)) := by
    rw [hA, ht]; unfold area; field_simp; ring
  have eA' : D.area p' q' v = - (A' * (D.x q' - D.x p')) := by
    rw [hA', ht']; unfold area; field_simp; ring
  have hp : 0 < A * A' := by
    rw [eA, eA'] at hs
    have : 0 < (A * A') * ((D.x q - D.x p) * (D.x q' - D.x p')) := by nlinarith
    exact pos_of_mul_pos_left this (mul_pos w w').le
  have hz : A + A' ≠ 0 := by
    intro h
    have e : A' = -A := by linarith
    rw [e] at hp; nlinarith [mul_self_nonneg A]
  have θ0 : 0 < A' / (A + A') := by
    have : A' / (A + A') = (A' ^ 2 + A * A') / (A + A') ^ 2 := by field_simp; ring
    rw [this]; positivity
  have θ0' : 0 < A / (A + A') := by
    have : A / (A + A') = (A ^ 2 + A * A') / (A + A') ^ 2 := by field_simp
    rw [this]; positivity
  set θ := A' / (A + A') with hθ
  set θ' := A / (A + A') with hθ'
  have θs : θ + θ' = 1 := by rw [hθ, hθ']; field_simp; ring
  have θA : θ * A = θ' * A' := by rw [hθ, hθ']; field_simp
  have := face_common (e := ![p, v, q]) (u := ![θ * (1 - t), 1 - θ, θ * t]) (f := ![p', v, q'])
    (w := ![θ' * (1 - t'), 1 - θ', θ' * t']) h h'
    (by intro i; fin_cases i <;> simp) (by intro i; fin_cases i <;> simp)
    (by intro i; fin_cases i
        · exact (mul_pos θ0 (by linarith)).le
        · change 0 ≤ 1 - θ; linarith
        · exact (mul_pos θ0 t0).le)
    (by intro i; fin_cases i
        · exact (mul_pos θ0' (by linarith)).le
        · change 0 ≤ 1 - θ'; linarith
        · exact (mul_pos θ0' t0').le)
    (by simp [Fin.sum_univ_three]; ring)
    (by simp [Fin.sum_univ_three]; linear_combination θ * ex - θ' * ex')
    (by simp [Fin.sum_univ_three]; linear_combination θA + θ * hA - θ' * hA')
  intro i hi
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact this 0 (mul_pos θ0 (by linarith))
  · simp
  · exact this 2 (mul_pos θ0 t0)

/-- There are at most `2 |V| - 6` triangular faces when four vertices are extreme. -/
theorem card_faces (hG : D.Generic) {Fs : Finset (Finset V)}
    (hF : ∀ S ∈ Fs, S.card = 3 ∧ D.Face S) {L R T B : V} (hL : ∀ v, v ≠ L → D.x L < D.x v)
    (hR : ∀ v, v ≠ R → D.x v < D.x R) (hT : ∀ v, v ≠ T → D.y v < D.y T)
    (hB : ∀ v, v ≠ B → D.y B < D.y v) (hLR : L ≠ R) (hTL : T ≠ L) (hTR : T ≠ R) (hBL : B ≠ L)
    (hBR : B ≠ R) : Fs.card + 6 ≤ 2 * Fintype.card V := by
  classical
  have ch : ∀ S : Fs, ∃ p v q, S.1 = {p, v, q} ∧ D.x p < D.x v ∧ D.x v < D.x q := fun S =>
    sorted hG (hF S.1 S.2).1
  choose P M Q hS h1 h2 using ch
  let g : Fs → V × Bool := fun S => (M S, decide (0 < D.area (P S) (Q S) (M S)))
  have ne : ∀ S, D.area (P S) (Q S) (M S) ≠ 0 := fun S =>
    hG.area_ne _ _ _ (fun h => by have := h1 S; have := h2 S; rw [h] at *; linarith)
      (fun h => by have := h1 S; rw [h] at this; exact lt_irrefl _ this)
      (fun h => by have := h2 S; rw [h] at this; exact lt_irrefl _ this)
  have ginj : Function.Injective g := by
    intro S S' h
    simp only [g, Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨hm, hs⟩ := h
    have f := (hF S.1 S.2).2; have f' := (hF S'.1 S'.2).2
    have a1 := h1 S; have a2 := h2 S; have b1 := h1 S'; have b2 := h2 S'
    have n1 := ne S; have n2 := ne S'
    rw [hS S] at f; rw [hS S'] at f'
    rw [← hm] at f' b1 b2 hs n2
    have pos : 0 < D.area (P S) (Q S) (M S) * D.area (P S') (Q S') (M S) := by
      rcases lt_or_gt_of_ne n1 with h | h
      · have : D.area (P S') (Q S') (M S) < 0 :=
          lt_of_le_of_ne (not_lt.1 fun h' => absurd (hs.2 h') (not_lt.2 h.le)) n2
        exact mul_pos_of_neg_of_neg h this
      · exact mul_pos h (hs.1 h)
    apply Subtype.ext
    rw [hS S, hS S', ← hm]
    exact Subset.antisymm (same_middle f f' a1 a2 b1 b2 pos)
      (same_middle f' f b1 b2 a1 a2 (by rwa [mul_comm]))
  let I : Finset (V × Bool) := (((univ.erase L).erase R) ×ˢ univ).erase (T, false) |>.erase (B, true)
  have gI : ∀ S, g S ∈ I := by
    intro S
    have a1 := h1 S; have a2 := h2 S
    have w : 0 < D.x (Q S) - D.x (P S) := by linarith
    simp only [I, mem_erase, mem_product, mem_univ, and_true, g, ne_eq, Prod.mk.injEq, not_and,
      decide_eq_false_iff_not, not_not, decide_eq_true_eq]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [h] at a1 a2 ⊢
      have y1 := hB (P S) (by rintro h; rw [h] at a1; exact lt_irrefl _ a1)
      have y2 := hB (Q S) (by rintro h; rw [h] at a2; exact lt_irrefl _ a2)
      simp only [not_lt]
      unfold area
      nlinarith [mul_pos (sub_pos.2 a1) (sub_pos.2 y2), mul_pos (sub_pos.2 a2) (sub_pos.2 y1)]
    · rw [h] at a1 a2 ⊢
      have y1 := hT (P S) (by rintro h; rw [h] at a1; exact lt_irrefl _ a1)
      have y2 := hT (Q S) (by rintro h; rw [h] at a2; exact lt_irrefl _ a2)
      unfold area
      nlinarith [mul_pos (sub_pos.2 a1) (sub_pos.2 y2), mul_pos (sub_pos.2 a2) (sub_pos.2 y1)]
    · rw [h] at a2
      exact absurd (hR (Q S) (by rintro h; rw [h] at a2; exact lt_irrefl _ a2)) (not_lt.2 a2.le)
    · rw [h] at a1
      exact absurd (hL (P S) (by rintro h; rw [h] at a1; exact lt_irrefl _ a1)) (not_lt.2 a1.le)
  have hc : Fs.card ≤ I.card := by
    rw [← Fintype.card_coe Fs, ← card_univ]
    exact card_le_card_of_injOn g (fun S _ => gI S) ginj.injOn
  have hcI : I.card + 6 = 2 * Fintype.card V := by
    have hTB : T ≠ B := by
      rintro rfl
      have := hT L hTL.symm; have := hB L hTL.symm; linarith
    have c2 : 2 ≤ Fintype.card V := by
      rw [← card_univ]; exact one_lt_card.2 ⟨L, mem_univ _, R, mem_univ _, hLR⟩
    have c4 : 4 ≤ Fintype.card V := by
      have : ({L, R, T, B} : Finset V).card = 4 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          <;> simp [hLR, hTB, hTL.symm, hTR.symm, hBL.symm, hBR.symm]
      rw [← this]; exact card_le_univ _
    simp only [I]
    rw [card_erase_of_mem, card_erase_of_mem, card_product, card_erase_of_mem, card_erase_of_mem]
    · simp only [card_univ, Fintype.card_bool]; omega
    · simp
    · simp [hLR.symm]
    · simp [hTL, hTR]
    · simp [hBL, hBR, hTB.symm]
  omega

end Disks.Lift
