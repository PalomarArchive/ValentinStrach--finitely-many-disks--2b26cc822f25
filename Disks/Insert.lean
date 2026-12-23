/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Inserting clusters one by one

`h A` stands for the dimension of the space of motions which vanish on the clusters of `A`, and
`e x y` for the number of interfaces between `x` and `y`.
-/

@[expose] public section


open Finset

namespace Disks

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- What is used about dimensions and interfaces. -/
structure Ins (h : Finset C → ℕ) (e : C → C → ℕ) (P0 : C → Prop) : Prop where
  symm : ∀ x y, e x y = e y x
  self : ∀ x, e x x = 0
  le_one : ∀ x y, e x y ≤ 1
  top : h univ = 0
  conn : ∀ A : Finset C, A.Nonempty → A ≠ univ → ∃ x ∉ A, 1 ≤ ∑ y ∈ A, e x y
  step : ∀ A : Finset C, ∀ x ∉ A, 1 ≤ ∑ y ∈ A, e x y → h A ≤ h (insert x A) + 1
  step_side : ∀ A : Finset C, ∀ x ∉ A, 1 ≤ ∑ y ∈ A, e x y → ¬ P0 x → h A ≤ h (insert x A)
  step_two : ∀ A : Finset C, ∀ x ∉ A, 2 ≤ ∑ y ∈ A, e x y → h A ≤ h (insert x A)

/-- Number of interfaces inside `A`, counted twice. -/
def ins (e : C → C → ℕ) (A : Finset C) : ℕ := ∑ x ∈ A, ∑ y ∈ A, e x y

namespace Ins

variable {h : Finset C → ℕ} {e : C → C → ℕ} {P0 : C → Prop} [DecidablePred P0] (H : Ins h e P0)
include H

theorem ins_insert {A : Finset C} {x : C} (hx : x ∉ A) :
    ins e (insert x A) = ins e A + 2 * ∑ y ∈ A, e x y := by
  unfold ins
  rw [sum_insert hx, sum_insert hx, H.self]
  have : ∀ u ∈ A, ∑ y ∈ insert x A, e u y = e x u + ∑ y ∈ A, e u y := fun u _ => by
    rw [sum_insert hx, H.symm u x]
  rw [sum_congr rfl this, sum_add_distrib]
  ring

omit H [DecidablePred P0] in
theorem compl_insert_card {A : Finset C} {x : C} (hx : x ∉ A) :
    (insert x A)ᶜ.card + 1 = Aᶜ.card := by
  rw [compl_insert, card_erase_add_one (mem_compl.2 hx)]

theorem bound : ∀ (k : ℕ) (A : Finset C), Aᶜ.card = k → A.Nonempty →
    h A ≤ (Aᶜ.filter P0).card := by
  intro k
  induction k with
  | zero =>
    intro A hA _
    have : A = univ := by simpa using hA
    subst this; simp [H.top]
  | succ k ih =>
    intro A hA hn
    obtain ⟨x, hx, hl⟩ := H.conn A hn (by rintro rfl; simp at hA)
    have := ih (insert x A) (by have := compl_insert_card hx; omega) (insert_nonempty _ _)
    rw [compl_insert, filter_erase] at this
    by_cases hp : P0 x
    · have m : x ∈ Aᶜ.filter P0 := by simp [hx, hp]
      have := card_erase_add_one m
      have := H.step A x hx hl
      omega
    · have := H.step_side A x hx hl hp
      have := card_erase_le (s := Aᶜ.filter P0) (a := x)
      omega

theorem tight : ∀ (k : ℕ) (A : Finset C), Aᶜ.card = k → A.Nonempty → (∀ x ∉ A, P0 x) →
    k ≤ h A → ins e univ = ins e A + 2 * k := by
  intro k
  induction k with
  | zero =>
    intro A hA _ _ _
    have : A = univ := by simpa using hA
    subst this; simp
  | succ k ih =>
    intro A hA hn h0 hk
    obtain ⟨x, hx, hl⟩ := H.conn A hn (by rintro rfl; simp at hA)
    have hc : (insert x A)ᶜ.card = k := by have := compl_insert_card hx; omega
    have b := H.bound k (insert x A) hc (insert_nonempty _ _)
    have b' := card_filter_le (insert x A)ᶜ P0
    have s := H.step A x hx hl
    have one : ∑ y ∈ A, e x y = 1 := by
      by_contra hne
      have := H.step_two A x hx (by omega)
      omega
    have := ih (insert x A) hc (insert_nonempty _ _)
      (fun y hy => h0 y fun hh => hy (mem_insert_of_mem hh)) (by omega)
    rw [H.ins_insert hx, one] at this
    omega

/-- The same with one more cluster `c` touching a side, inserted as soon as possible. -/
theorem tight_side {c : C} : ∀ (k : ℕ) (A : Finset C) (l : C), Aᶜ.card = k + 1 → l ∈ A → c ∉ A →
    (∀ x ∉ A, x ≠ c → P0 x) → ¬ P0 c → (∀ y ∈ A, y ≠ l → e c y = 0) →
    k ≤ h A → ins e univ = ins e A + 2 * (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro A l hA hl hc h0 hnc hz _
    have hn : A.Nonempty := ⟨l, hl⟩
    have hs : ∑ y ∈ A, e c y = e c l := sum_eq_single l (fun y hy hne => hz y hy hne)
      (fun h => absurd hl h)
    obtain ⟨x, hx, hx1⟩ := H.conn A hn (by rintro rfl; simp at hA)
    have hU : insert c A = univ := by
      have := compl_insert_card hc
      have : (insert c A)ᶜ.card = 0 := by omega
      rwa [card_eq_zero, compl_eq_empty_iff] at this
    have : x = c := by
      have : x ∈ insert c A := by rw [hU]; exact mem_univ _
      exact (mem_insert.1 this).resolve_right hx
    subst this
    have h1 := H.ins_insert hx
    rw [hU] at h1
    have := H.le_one x l
    omega
  | succ k ih =>
    intro A l hA hl hc h0 hnc hz hk
    have hn : A.Nonempty := ⟨l, hl⟩
    have hs : ∑ y ∈ A, e c y = e c l := sum_eq_single l (fun y hy hne => hz y hy hne)
      (fun h => absurd hl h)
    by_cases hcl : e c l = 0
    · obtain ⟨x, hx, hx1⟩ := H.conn A hn (by rintro rfl; simp at hA)
      have hxc : x ≠ c := by rintro rfl; omega
      have hcard : (insert x A)ᶜ.card = k + 1 := by have := compl_insert_card hx; omega
      have b := H.bound _ (insert x A) hcard (insert_nonempty _ _)
      have b' : ((insert x A)ᶜ.filter P0).card ≤ k := by
        have : (insert x A)ᶜ.filter P0 ⊆ ((insert x A)ᶜ).erase c := by
          intro y hy
          refine mem_erase.2 ⟨?_, (mem_filter.1 hy).1⟩
          rintro rfl; exact hnc (mem_filter.1 hy).2
        have := card_le_card this
        have := card_erase_add_one (show c ∈ (insert x A)ᶜ by simp [hc, hxc.symm])
        omega
      have s := H.step A x hx hx1
      have one : ∑ y ∈ A, e x y = 1 := by
        by_contra hne
        have := H.step_two A x hx (by omega)
        omega
      have := ih (insert x A) x hcard (mem_insert_self _ _) (by simp [hc, hxc.symm])
        (fun y hy hyc => h0 y (fun hh => hy (mem_insert_of_mem hh)) hyc) hnc
        (by
          intro y hy hyx
          have hy := (mem_insert.1 hy).resolve_left hyx
          by_cases hyl : y = l
          · rw [hyl]; exact hcl
          · exact hz y hy hyl) (by omega)
      rw [H.ins_insert hx, one] at this
      omega
    · have hcard : (insert c A)ᶜ.card = k + 1 := by have := compl_insert_card hc; omega
      have one : ∑ y ∈ A, e c y = 1 := by have := H.le_one c l; omega
      have s := H.step_side A c hc (by omega) hnc
      have := H.tight _ (insert c A) hcard (insert_nonempty _ _)
        (fun y hy => by
          rw [mem_insert, not_or] at hy; exact h0 y hy.2 hy.1) (by omega)
      rw [H.ins_insert hc, one] at this
      omega

/-- The classification of the possible families of clusters. `t x` is the number of sides which
`x` touches, `d` the dimension of the motions. -/
theorem classify {t : C → ℕ} {d : ℕ} (hP : ∀ x, P0 x ↔ t x = 0) (hd : 1 ≤ d) (sides : 4 ≤ ∑ x, t x)
    (low : 6 * Fintype.card C ≤ 2 * d + ins e univ + 2 * ∑ x, min (t x) 3)
    (cnt : ins e univ + 2 * (univ.filter fun x => t x ≠ 0).card ≤ 4 + 4 * d)
    (r3 : (∃ x, 3 ≤ t x) → d ≤ h (univ.filter fun x => 3 ≤ t x) ∧
      ins e (univ.filter fun x => 3 ≤ t x) = 0)
    (r2 : ∀ x, t x = 2 → d ≤ h {x} + 1) (r1 : ∀ x, t x = 1 → d ≤ h {x} + 2) :
    ∃ x y, x ≠ y ∧ (univ : Finset C) = {x, y} ∧ t x = 2 ∧ t y = 2 ∧ e x y = 1 ∧ d = 1 := by
  set p0 := (univ.filter fun x => t x = 0).card with e0
  set p1 := (univ.filter fun x => t x = 1).card with e1
  set p2 := (univ.filter fun x => t x = 2).card with e2
  set p3 := (univ.filter fun x => 3 ≤ t x).card with e3
  have hC : Fintype.card C = p0 + p1 + p2 + p3 := by
    rw [← card_univ, e0, e1, e2, e3, card_filter, card_filter, card_filter, card_filter,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, card_eq_sum_ones]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> omega
  have hm : ∑ x, min (t x) 3 = p1 + 2 * p2 + 3 * p3 := by
    rw [e1, e2, e3, card_filter, card_filter, card_filter, mul_sum, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> omega
  have hs : (univ.filter fun x => t x ≠ 0).card = p1 + p2 + p3 := by
    rw [e1, e2, e3, card_filter, card_filter, card_filter, card_filter,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> omega
  have hP' : ∀ A : Finset C, (Aᶜ.filter P0).card ≤ p0 := fun A => card_le_card fun x hx => by
    simpa [hP] using (mem_filter.1 hx).2
  rw [hC, hm] at low
  rw [hs] at cnt
  by_cases c3 : ∃ x, 3 ≤ t x
  · exfalso
    obtain ⟨a, b⟩ := r3 c3
    obtain ⟨x, hx⟩ := c3
    set A := univ.filter fun x => 3 ≤ t x with hA
    have hn : A.Nonempty := ⟨x, by simp [hA, hx]⟩
    have h3 : 1 ≤ p3 := card_pos.2 hn
    have bd := (H.bound _ A rfl hn).trans (hP' A)
    have z1 : p1 = 0 := by omega
    have z2 : p2 = 0 := by omega
    have hcA : Aᶜ.card = p0 := by have := card_add_card_compl A; omega
    have := H.tight p0 A hcA hn (by
      intro y hy
      rw [hP]
      have h1 : y ∉ univ.filter fun x => t x = 1 := by rw [card_eq_zero.1 z1]; simp
      have h2 : y ∉ univ.filter fun x => t x = 2 := by rw [card_eq_zero.1 z2]; simp
      simp [hA] at hy h1 h2
      omega) (by omega)
    omega
  have z3 : p3 = 0 := by
    rw [e3, card_eq_zero, filter_eq_empty_iff]
    intro x _ hx; exact c3 ⟨x, hx⟩
  have hs4 : 4 ≤ p1 + 2 * p2 := by
    have : ∑ x, t x = ∑ x, min (t x) 3 := sum_congr rfl fun x _ => by
      have : ¬ 3 ≤ t x := fun h => c3 ⟨x, h⟩
      omega
    omega
  by_cases c2 : ∃ x, t x = 2
  · obtain ⟨x, hx⟩ := c2
    have b := (H.bound _ {x} rfl (singleton_nonempty _)).trans (hP' {x})
    have r := r2 x hx
    have q2 : p2 = 2 := by omega
    have q1 : p1 = 0 := by omega
    obtain ⟨u, v, huv, hset⟩ := card_eq_two.1 q2
    obtain ⟨y, hxy, hset⟩ : ∃ y, x ≠ y ∧ (univ.filter fun x => t x = 2) = {x, y} := by
      have : x ∈ univ.filter fun x => t x = 2 := by simp [hx]
      rw [hset] at this ⊢
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact ⟨v, huv, rfl⟩
      · exact ⟨u, huv.symm, pair_comm _ _⟩
    have hy : t y = 2 := by
      have : y ∈ univ.filter fun x => t x = 2 := by rw [hset]; simp
      simpa using this
    have hc : ({x} : Finset C)ᶜ.card = p0 + 1 := by
      have := card_add_card_compl ({x} : Finset C)
      rw [card_singleton] at this; omega
    have T := H.tight_side (c := y) p0 {x} x hc (by simp) (by simpa using hxy.symm) (by
      intro w hw hwy
      rw [hP]
      have h1 : w ∉ univ.filter fun x => t x = 1 := by rw [card_eq_zero.1 q1]; simp
      have h2 : w ∉ univ.filter fun x => t x = 2 := by
        rw [hset]; simp only [mem_singleton] at hw; simp [hw, hwy]
      have h3 : ¬ 3 ≤ t w := fun h => c3 ⟨w, h⟩
      simp at h1 h2
      omega) (by rw [hP]; omega) (by simp) (by omega)
    have i0 : ins e {x} = 0 := by simp [ins, H.self]
    have z0 : p0 = 0 := by omega
    have hU : (univ : Finset C) = {x, y} := by
      symm; rw [← card_eq_iff_eq_univ, card_pair hxy]; omega
    refine ⟨x, y, hxy, hU, hx, hy, ?_, by omega⟩
    have : ins e univ = 2 * e x y := by
      rw [hU]; unfold ins
      rw [sum_pair hxy, sum_pair hxy, sum_pair hxy, H.self, H.self, H.symm y x]; ring
    omega
  · exfalso
    have z2 : p2 = 0 := by
      rw [e2, card_eq_zero, filter_eq_empty_iff]
      intro x _ hx; exact c2 ⟨x, hx⟩
    obtain ⟨x, hx⟩ : ∃ x, t x = 1 := by
      have : 0 < p1 := by omega
      obtain ⟨x, hx⟩ := card_pos.1 this
      exact ⟨x, by simpa using hx⟩
    have b := (H.bound _ {x} rfl (singleton_nonempty _)).trans (hP' {x})
    have := r1 x hx
    omega

end Ins

end Disks
