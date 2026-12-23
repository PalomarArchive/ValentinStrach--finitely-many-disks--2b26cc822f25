/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Disks.Fields
public import Disks.Insert

/-!
# Dimensions of the motions, cluster by cluster
-/

@[expose] public section


open Finset Module

set_option linter.unusedSectionVars false

namespace Disks

/-! ### Linear algebra -/

section
variable {V M : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]

theorem rank_step (P Q : Submodule ℝ V) (L : V →ₗ[ℝ] M) (h : ∀ w ∈ P, L w = 0 → w ∈ Q) :
    finrank ℝ P ≤ finrank ℝ Q + finrank ℝ M := by
  have a := LinearMap.finrank_range_add_finrank_ker (L.domRestrict P)
  have b := Submodule.finrank_le (LinearMap.range (L.domRestrict P))
  have c : finrank ℝ (LinearMap.ker (L.domRestrict P)) ≤ finrank ℝ Q := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := ((P.subtype.comp (LinearMap.ker (L.domRestrict P)).subtype).codRestrict Q ?_)) ?_
    · rintro ⟨⟨w, hw⟩, hk⟩
      exact h w hw (by simpa using hk)
    · rintro ⟨⟨u, hu⟩, hk⟩ ⟨⟨v, hv⟩, hk'⟩ e
      have : u = v := congrArg Subtype.val e
      subst this; rfl
  omega

theorem rank_ker {ι : Type*} [Fintype ι] (φ : ι → V →ₗ[ℝ] ℝ) (Q : Submodule ℝ V)
    (h : ∀ w, (∀ i, φ i w = 0) → w ∈ Q) : finrank ℝ V ≤ finrank ℝ Q + Fintype.card ι := by
  have := rank_step ⊤ Q (LinearMap.pi φ) fun w _ hw => h w fun i => congrFun hw i
  rwa [finrank_top, finrank_fintype_fun_eq_card] at this
end

variable {n : ℕ} {z : Config n}

/-- Clusters. -/
abbrev Cl (z : Config n) := (G1 z).ConnectedComponent

theorem cl_surj (c : Cl z) : ∃ i, cl z i = c := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h i => exact ⟨i, rfl⟩

noncomputable instance : Fintype (Cl z) := by
  classical
  exact Fintype.ofSurjective (cl z) cl_surj

noncomputable instance : DecidableEq (Cl z) := Classical.decEq _

/-- Motions which vanish on the clusters of `A`. -/
def KA (z : Config n) (A : Finset (Cl z)) : Submodule ℝ (Config n) where
  carrier := {w | w ∈ N z ∧ ∀ i, cl z i ∈ A → fld z i w = 0}
  zero_mem' := ⟨(N z).zero_mem, fun i _ => map_zero _⟩
  add_mem' := fun hu hv => ⟨(N z).add_mem hu.1 hv.1, fun i hi => by
    rw [map_add, hu.2 i hi, hv.2 i hi, add_zero]⟩
  smul_mem' := fun c u hu => ⟨(N z).smul_mem c hu.1, fun i hi => by
    rw [map_smul, hu.2 i hi, smul_zero]⟩

theorem mem_KA {A : Finset (Cl z)} {w : Config n} :
    w ∈ KA z A ↔ w ∈ N z ∧ ∀ i, cl z i ∈ A → fld z i w = 0 := Iff.rfl

theorem KA_insert {A : Finset (Cl z)} {w : Config n} (hw : w ∈ KA z A) {i : Fin n}
    (h : fld z i w = 0) : w ∈ KA z (insert (cl z i) A) := by
  refine ⟨hw.1, fun j hj => ?_⟩
  rcases mem_insert.1 hj with e | e
  · rw [fld_cl e hw.1, h]
  · exact hw.2 j e

/-- Dimension. -/
noncomputable def hA (z : Config n) (A : Finset (Cl z)) : ℕ := finrank ℝ (KA z A)

open Classical in
/-- Pairs of discs giving an interface between two clusters. -/
noncomputable def eP (z : Config n) (x y : Cl z) : Finset (Fin n × Fin n) :=
  univ.filter fun p => cl z p.1 = x ∧ cl z p.2 = y ∧ Inter z (cl z) p.1 p.2

theorem mem_eP {x y : Cl z} {p : Fin n × Fin n} :
    p ∈ eP z x y ↔ cl z p.1 = x ∧ cl z p.2 = y ∧ Inter z (cl z) p.1 p.2 := by simp [eP]

/-- Number of interfaces between two clusters. -/
noncomputable def eI (z : Config n) (x y : Cl z) : ℕ := (eP z x y).card

open Classical in
theorem sum_eI (x : Cl z) (A : Finset (Cl z)) : ∑ y ∈ A, eI z x y =
    (univ.filter fun p : Fin n × Fin n => cl z p.1 = x ∧ cl z p.2 ∈ A ∧ Inter z (cl z) p.1 p.2).card := by
  rw [card_eq_sum_card_fiberwise (f := fun p : Fin n × Fin n => cl z p.2) (t := A)
    (fun p hp => (mem_filter.1 hp).2.2.1)]
  refine sum_congr rfl fun y hy => ?_
  unfold eI
  congr 1
  ext p
  simp only [mem_eP, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2 ▸ hy, h3⟩, h2⟩
  · rintro ⟨⟨h1, -, h3⟩, h2⟩; exact ⟨h1, h2, h3⟩

open Classical in
/-- The sides touched by a cluster. -/
noncomputable def sdc (z : Config n) (x : Cl z) : Finset Side :=
  univ.filter fun s => ∃ i, cl z i = x ∧ Touch z i s

theorem mem_sdc {x : Cl z} {s : Side} : s ∈ sdc z x ↔ ∃ i, cl z i = x ∧ Touch z i s := by
  simp [sdc]

theorem sd_cl (hC : Crit z) {i : Fin n} {s : Side} (h : s ∈ sdc z (cl z i)) {w : Config n}
    (hw : w ∈ N z) : sd s (fld z i w) = 0 := by
  obtain ⟨j, h1, h2⟩ := mem_sdc.1 h
  rw [← fld_cl h1 hw]
  exact fld_side (radius_pos hC.opt) hw h2

theorem ins_ok (hC : Crit z) : Ins (hA z) (eI z) fun x => (sdc z x).card = 0 := by
  classical
  have hp := radius_pos hC.opt
  have pick : ∀ (A : Finset (Cl z)) (x), x ∉ A → 1 ≤ ∑ y ∈ A, eI z x y →
      ∃ i j, cl z i = x ∧ cl z j ∈ A ∧ Inter z (cl z) i j := by
    intro A x _ h
    rw [sum_eI] at h
    obtain ⟨p, hp⟩ := card_pos.1 h
    exact ⟨p.1, p.2, (mem_filter.1 hp).2⟩
  have ev0 : ∀ {A : Finset (Cl z)} {i j : Fin n} {w}, Inter z (cl z) i j → cl z j ∈ A → w ∈ KA z A →
      evl (cpt z i j) (fld z i w) = 0 := by
    intro A i j w h hj hw
    rw [fld_contact hC hw.1 h.1, hw.2 j hj, map_zero]
  constructor
  · intro x y
    unfold eI
    refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1, h2, h3⟩ := mem_eP.1 hp
      exact mem_eP.2 ⟨h2, h1, h3.symm⟩
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro p hp
      obtain ⟨h1, h2, h3⟩ := mem_eP.1 hp
      exact ⟨(p.2, p.1), mem_eP.2 ⟨h2, h1, h3.symm⟩, rfl⟩
  · intro x
    unfold eI
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_eP.1 hp
    exact h3.2 (h1.trans h2.symm)
  · intro x y
    unfold eI
    rw [card_le_one]
    intro p hp q hq
    obtain ⟨h1, h2, h3⟩ := mem_eP.1 hp
    obtain ⟨h1', h2', h3'⟩ := mem_eP.1 hq
    have := inter_unique hC h3' h3 (h1.trans h1'.symm) (h2.trans h2'.symm)
    exact Prod.ext this.1 this.2
  · unfold hA
    have : KA z univ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      funext i
      exact fld_eq_zero hp (hw.2 i (mem_univ _))
    rw [this, finrank_bot]
  · intro A hA' hne
    obtain ⟨a, ha⟩ := hA'
    obtain ⟨b, hb⟩ : ∃ b, b ∉ A := by
      by_contra h
      push Not at h
      exact hne (eq_univ_iff_forall.2 h)
    obtain ⟨i, rfl⟩ := cl_surj a
    obtain ⟨j, rfl⟩ := cl_surj b
    obtain ⟨p⟩ := tan_connected hC j i
    obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {k | cl z k ∉ A} hb (by simpa using ha)
    have h2 : cl z d.snd ∈ A := by simpa using h2
    refine ⟨cl z d.fst, h1, ?_⟩
    rw [sum_eI]
    exact card_pos.2 ⟨(d.fst, d.snd), by
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨h2, d.adj, fun e => h1 (e ▸ h2)⟩⟩
  · intro A x hx h
    obtain ⟨i, j, rfl, hj, hij⟩ := pick A x hx h
    have := rank_step (KA z A) (KA z (insert (cl z i) A))
      ((LinearMap.fst ℝ ℝ Plane).comp (fld z i)) fun w hw h0 =>
        KA_insert hw (zero_of_evl (ev0 hij hj hw) h0)
    rwa [finrank_self] at this
  · intro A x hx h hs
    obtain ⟨i, j, rfl, hj, hij⟩ := pick A x hx h
    obtain ⟨s, hs⟩ := card_pos.1 (Nat.pos_of_ne_zero hs)
    refine Submodule.finrank_mono fun w hw => KA_insert hw ?_
    exact zero_of_side (cpt_mem hC.opt.1 hp i j) (ev0 hij hj hw) (sd_cl hC hs hw.1)
  · intro A x hx h
    rw [sum_eI] at h
    obtain ⟨p, hp', q, hq', hpq⟩ := one_lt_card.1 h
    simp only [mem_filter, mem_univ, true_and] at hp' hq'
    obtain ⟨h1, h2, h3⟩ := hp'
    obtain ⟨h1', h2', h3'⟩ := hq'
    subst h1
    refine Submodule.finrank_mono fun w hw => KA_insert hw ?_
    have hne : cpt z p.1 p.2 ≠ cpt z q.1 q.2 := by
      intro e
      have a : q.1 = p.1 := (cpt_inj hC.opt.1 hp h3.1 h3'.1 e).resolve_right fun e' =>
        hx (by rw [← h1', e']; exact h2)
      have b : q.2 = p.2 := (cpt_inj hC.opt.1 hp h3.1 h3'.1.symm (by rw [e, cpt_comm])).resolve_left
        fun e' => hx (by rw [← e']; exact h2')
      exact hpq (Prod.ext a.symm b.symm)
    refine zero_of_two hne (ev0 h3 h2 hw) ?_
    rw [← fld_cl h1' hw.1]
    exact ev0 h3' h2' hw

/-- Three sides determine a field. -/
theorem three_sides {S : Finset Side} (hS : 3 ≤ S.card) {f : Fld} (h : ∀ s ∈ S, sd s f = 0) :
    f = 0 := by
  have : ∀ S : Finset Side, 3 ≤ S.card →
      ((0, false) ∈ S ∧ (0, true) ∈ S ∧ ((1, false) ∈ S ∨ (1, true) ∈ S)) ∨
      ((1, false) ∈ S ∧ (1, true) ∈ S ∧ ((0, false) ∈ S ∨ (0, true) ∈ S)) := by decide
  rcases this S hS with ⟨a, b, c | c⟩ | ⟨a, b, c | c⟩
  all_goals
    have a := h _ a; have b := h _ b; have c := h _ c
    simp only [sd_false, sd_true] at a b c
    exact fld_zero_of (by linarith) (by linarith) (by linarith)

/-- A linear form which does not vanish on the fields allowed by two sides. -/
def gen : Fld →ₗ[ℝ] ℝ where
  toFun f := f.1 + 3 * f.2 0 + 5 * f.2 1
  map_add' f g := by simp; ring
  map_smul' c f := by simp; ring

theorem two_sides {S : Finset Side} (hS : 2 ≤ S.card) {f : Fld} (h : ∀ s ∈ S, sd s f = 0)
    (h0 : gen f = 0) : f = 0 := by
  have h0 : f.1 + 3 * f.2 0 + 5 * f.2 1 = 0 := h0
  obtain ⟨⟨k, b⟩, hs, ⟨l, c⟩, ht, hst⟩ := one_lt_card.1 hS
  have a := h _ hs; have b' := h _ ht
  fin_cases k <;> fin_cases l <;> cases b <;> cases c <;> first
    | exact absurd rfl hst
    | (simp only [sd_false, sd_true] at a b'
       simp at a b'
       exact fld_zero_of (by linarith) (by linarith) (by linarith))

theorem one_side {s : Side} {f : Fld} (h : sd s f = 0) (h0 : f.1 = 0) (h1 : f.2 (1 - s.1) = 0) :
    f = 0 := by
  obtain ⟨k, b⟩ := s
  fin_cases k <;> cases b <;> simp only [sd_false, sd_true] at h <;> simp at h h1 <;>
    exact fld_zero_of h0 (by linarith) (by linarith)

theorem KA_single {w : Config n} (hw : w ∈ N z) {i : Fin n} (h : fld z i w = 0) :
    w ∈ KA z {cl z i} :=
  ⟨hw, fun j hj => by rw [fld_cl (mem_singleton.1 hj) hw, h]⟩

end Disks
