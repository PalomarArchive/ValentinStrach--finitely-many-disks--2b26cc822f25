/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Disks.Connect

/-!
# Clusters and their fields

A motion which keeps the contacts moves each cluster by a field `x ↦ κ x + b`.
-/

@[expose] public section


open Finset Module

set_option linter.unusedSectionVars false

namespace Disks

variable {n : ℕ} {z : Config n}

/-- A field `x ↦ κ x + b` is the pair `(κ, b)`. -/
abbrev Fld := ℝ × Plane

/-- The field of disc `i` for the velocity `w`. -/
noncomputable def fld (z : Config n) (i : Fin n) : Config n →ₗ[ℝ] Fld where
  toFun w := ((w i).2 / (z i).2, (w i).1 - ((w i).2 / (z i).2) • (z i).1)
  map_add' u v := by
    ext k
    · simp [add_div]
    · simp; ring
  map_smul' c u := by
    ext k
    · simp [mul_div_assoc]
    · simp; ring

theorem fld_fst (w : Config n) (i : Fin n) : (fld z i w).1 = (w i).2 / (z i).2 := rfl
theorem fld_snd (w : Config n) (i : Fin n) (k : Fin 2) :
    (fld z i w).2 k = (w i).1 k - (w i).2 / (z i).2 * (z i).1 k := by simp [fld]

theorem fld_eq_zero (hp : ∀ i, 0 < (z i).2) {w : Config n} {i : Fin n} (h : fld z i w = 0) :
    w i = 0 := by
  have h1 : (w i).2 / (z i).2 = 0 := congrArg Prod.fst h
  have h2 : (w i).1 - ((w i).2 / (z i).2) • (z i).1 = 0 := congrArg Prod.snd h
  rw [h1, zero_smul, sub_zero] at h2
  exact Prod.ext h2 ((div_eq_zero_iff.1 h1).resolve_right (hp i).ne')

/-- The value of a field at a point. -/
def evl (q : Plane) : Fld →ₗ[ℝ] Plane where
  toFun f := f.1 • q + f.2
  map_add' f g := by simp only [Prod.fst_add, Prod.snd_add]; module
  map_smul' c f := by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; module

theorem evl_apply (q : Plane) (f : Fld) (k : Fin 2) : evl q f k = f.1 * q k + f.2 k := by
  simp [evl]

/-- The normal component of a field along a side. -/
def sd (s : Side) : Fld →ₗ[ℝ] ℝ where
  toFun f := (if s.2 then f.1 else 0) + f.2 s.1
  map_add' f g := by split_ifs <;> simp <;> ring
  map_smul' c f := by split_ifs <;> simp; ring

theorem sd_false (k : Fin 2) (f : Fld) : sd (k, false) f = f.2 k := by simp [sd]
theorem sd_true (k : Fin 2) (f : Fld) : sd (k, true) f = f.1 + f.2 k := by simp [sd]

theorem fld_zero_of {f : Fld} (h0 : f.1 = 0) (h1 : f.2 0 = 0) (h2 : f.2 1 = 0) : f = 0 := by
  refine Prod.ext h0 ?_
  ext k; fin_cases k
  · exact h1
  · exact h2

/-- A field with zero dilation and a zero is zero. -/
theorem zero_of_evl {q : Plane} {f : Fld} (h : evl q f = 0) (h0 : f.1 = 0) : f = 0 := by
  have := fun k => congrArg (fun p : Plane => p k) h
  simp only [evl_apply, h0, zero_mul, zero_add, PiLp.zero_apply] at this
  exact fld_zero_of h0 (this 0) (this 1)

theorem zero_of_two {q q' : Plane} {f : Fld} (hq : q ≠ q') (h : evl q f = 0) (h' : evl q' f = 0) :
    f = 0 := by
  refine zero_of_evl h ?_
  by_contra h0
  refine hq ?_
  ext k
  have a := congrArg (fun p : Plane => p k) h
  have b := congrArg (fun p : Plane => p k) h'
  simp only [evl_apply, PiLp.zero_apply] at a b
  exact mul_left_cancel₀ h0 (by linarith)

theorem zero_of_side {q : Plane} {f : Fld} (hq : ∀ k, 0 < q k ∧ q k < 1) (h : evl q f = 0)
    {s : Side} (hs : sd s f = 0) : f = 0 := by
  refine zero_of_evl h ?_
  obtain ⟨k, b⟩ := s
  have a := congrArg (fun p : Plane => p k) h
  simp only [evl_apply, PiLp.zero_apply] at a
  cases b
  · rw [sd_false] at hs
    rw [hs, add_zero] at a
    exact (mul_eq_zero.1 a).resolve_right (hq k).1.ne'
  · rw [sd_true] at hs
    have : f.1 * (q k - 1) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith [(hq k).2])

/-- The contact point of two discs. -/
noncomputable def cpt (z : Config n) (i j : Fin n) : Plane :=
  ((z i).2 + (z j).2)⁻¹ • ((z j).2 • (z i).1 + (z i).2 • (z j).1)

theorem cpt_apply (i j : Fin n) (k : Fin 2) : cpt z i j k =
    ((z j).2 * (z i).1 k + (z i).2 * (z j).1 k) / ((z i).2 + (z j).2) := by
  simp [cpt]; ring

theorem cpt_comm (i j : Fin n) : cpt z i j = cpt z j i := by
  ext k; rw [cpt_apply, cpt_apply, add_comm (z i).2, add_comm (_ * _)]

theorem cpt_mem (hz : Feasible z) (hp : ∀ i, 0 < (z i).2) (i j : Fin n) (k : Fin 2) :
    0 < cpt z i j k ∧ cpt z i j k < 1 := by
  have a := center_pos hz hp i k; have b := center_pos hz hp j k
  have ri := hp i; have rj := hp j
  rw [cpt_apply]
  refine ⟨div_pos (add_pos (mul_pos rj a.1) (mul_pos ri b.1)) (by linarith), ?_⟩
  rw [div_lt_one (by linarith)]
  nlinarith [mul_pos rj (sub_pos.2 a.2), mul_pos ri (sub_pos.2 b.2)]

/-- Contact points of different pairs are different. -/
theorem cpt_inj (hz : Feasible z) (hp : ∀ i, 0 < (z i).2) {i j i' j' : Fin n} (h : Tan z i j)
    (h' : Tan z i' j') (he : cpt z i j = cpt z i' j') : i' = i ∨ i' = j := by
  by_contra hc
  push Not at hc
  have ri := hp i; have rj := hp j; have ri' := hp i'; have rj' := hp j'
  have R : 0 < (z i).2 + (z j).2 := by linarith
  have R' : 0 < (z i').2 + (z j').2 := by linarith
  have := contact_power hz hp h hc.1 hc.2 (l := (z i).2 / ((z i).2 + (z j).2)) (by field_simp)
  have e : ∀ k, (1 - (z i).2 / ((z i).2 + (z j).2)) * (z i).1 k
      + (z i).2 / ((z i).2 + (z j).2) * (z j).1 k = cpt z i' j' k := fun k => by
    rw [← he, cpt_apply]; field_simp; ring
  rw [e, e, cpt_apply, cpt_apply] at this
  have s := h'.sq
  have : 0 < (z i').2 ^ 2 / ((z i').2 + (z j').2) ^ 2 * (((z i').1 0 - (z j').1 0) ^ 2
      + ((z i').1 1 - (z j').1 1) ^ 2) - (z i').2 ^ 2 := by
    convert this using 2
    field_simp; ring
  rw [s] at this
  field_simp at this
  linarith

/-- The motions which keep the contacts. -/
def N (z : Config n) : Submodule ℝ (Config n) where
  carrier := {w | Keep z w}
  zero_mem' := ⟨fun i j _ => by simp [dotp], fun i s _ => by split_ifs <;> simp⟩
  add_mem' := by
    rintro u v hu hv
    refine ⟨fun i j h => ?_, fun i s h => ?_⟩
    · have a := hu.1 i j h; have b := hv.1 i j h
      simp only [dotp, Pi.add_apply, Prod.fst_add, Prod.snd_add, PiLp.sub_apply,
        PiLp.add_apply] at *
      linarith
    · have a := hu.2 i s h; have b := hv.2 i s h
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, PiLp.add_apply]
      split_ifs at * <;> linarith
  smul_mem' := by
    rintro c u hu
    refine ⟨fun i j h => ?_, fun i s h => ?_⟩
    · have a := hu.1 i j h
      simp only [dotp, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul] at *
      linear_combination c * a
    · have a := hu.2 i s h
      simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]
      split_ifs at * <;> rw [a]
      ring

theorem mem_N {w : Config n} : w ∈ N z ↔ Keep z w := Iff.rfl

/-- The fields of two tangent discs agree at the contact point. -/
theorem fld_contact (hC : Crit z) {w : Config n} (hw : w ∈ N z) {i j : Fin n} (h : Tan z i j) :
    evl (cpt z i j) (fld z i w) = evl (cpt z i j) (fld z j w) := by
  have hp := radius_pos hC.opt
  have ri := hp i; have rj := hp j
  ext k
  have := congrArg (fun p : Plane => p k) (hC.par w hw i j h)
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this
  rw [evl_apply, evl_apply, fld_fst, fld_fst, fld_snd, fld_snd, cpt_apply]
  have R : (z i).2 + (z j).2 ≠ 0 := by positivity
  field_simp at this ⊢
  linear_combination (z i).2 * (z j).2 * this

theorem fld_side (hp : ∀ i, 0 < (z i).2) {w : Config n} (hw : w ∈ N z) {i : Fin n} {s : Side}
    (h : Touch z i s) : sd s (fld z i w) = 0 := by
  have a := hw.2 i s h
  have ri := hp i
  obtain ⟨k, b⟩ := s
  unfold Touch at h
  cases b
  · simp only [Bool.false_eq_true, ite_false] at a h
    rw [sd_false, fld_snd, a, h]; field_simp; ring
  · simp only [ite_true] at a h
    rw [sd_true, fld_fst, fld_snd, a, h]; field_simp; ring

/-- Contacts between discs which always have the same field. -/
def G1 (z : Config n) : SimpleGraph (Fin n) where
  Adj i j := Tan z i j ∧ ∀ w ∈ N z, fld z i w = fld z j w
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun w hw => (h.2 w hw).symm⟩⟩
  loopless := ⟨fun _ h => h.1.1 rfl⟩

/-- The cluster of a disc. -/
def cl (z : Config n) (i : Fin n) : (G1 z).ConnectedComponent := (G1 z).connectedComponentMk i

theorem fld_cl {i j : Fin n} (h : cl z i = cl z j) {w : Config n} (hw : w ∈ N z) :
    fld z i w = fld z j w := by
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact h
  induction p with
  | nil => rfl
  | cons h' p ih => exact (h'.2 w hw).trans (ih (SimpleGraph.ConnectedComponent.sound ⟨p⟩))

theorem inter_ne {i j : Fin n} (h : Inter z (cl z) i j) : ∃ w ∈ N z, fld z i w ≠ fld z j w := by
  by_contra hc
  push Not at hc
  exact h.2 (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ⟨h.1, hc⟩))

theorem noTri (hC : Crit z) : NoTri z (cl z) := by
  have hp := radius_pos hC.opt
  rintro i j v hij hi hj
  obtain ⟨w, hw, hne⟩ := inter_ne hij
  refine hne ?_
  rcases v with k | s
  · have hki : Tan z k i := hi
    have hkj : Tan z k j := hj
    have T : ∀ a b : Fin 3, a ≠ b → Tan z (![i, j, k] a) (![i, j, k] b) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl hab
        | exact hij.1
        | exact hij.1.symm
        | exact hki
        | exact hki.symm
        | exact hkj
        | exact hkj.symm
    obtain ⟨c, h1, h2⟩ := triangle_common_field (p := fun a => (z (![i, j, k] a)).1)
      (w := fun a => (w (![i, j, k] a)).1) (r := fun a => (z (![i, j, k] a)).2)
      (ρ := fun a => (w (![i, j, k] a)).2) (fun a => hp _)
      (fun a b hab => by rw [← dist_eq_norm]; exact (T a b hab).2)
      (fun a b hab => hC.par w hw _ _ (T a b hab))
    have e0 : (w i).2 = c * (z i).2 := h1 0
    have e1 : (w j).2 = c * (z j).2 := h1 1
    have e2 : (w i).1 - (w j).1 = c • ((z i).1 - (z j).1) := h2 0 1
    have q0 : (w i).2 / (z i).2 = c := by rw [e0]; exact mul_div_cancel_right₀ _ (hp i).ne'
    have q1 : (w j).2 / (z j).2 = c := by rw [e1]; exact mul_div_cancel_right₀ _ (hp j).ne'
    refine Prod.ext (by rw [fld_fst, fld_fst, q0, q1]) ?_
    show (w i).1 - ((w i).2 / (z i).2) • (z i).1 = (w j).1 - ((w j).2 / (z j).2) • (z j).1
    rw [q0, q1]
    rw [smul_sub] at e2
    exact sub_eq_sub_iff_sub_eq_sub.2 e2
  · refine sub_eq_zero.1 (zero_of_side (cpt_mem hC.opt.1 hp i j) ?_ (s := s) ?_)
    · rw [map_sub, fld_contact hC hw hij.1, sub_self]
    · rw [map_sub, fld_side hp hw hi, fld_side hp hw hj, sub_self]

/-- Two clusters have at most one interface. -/
theorem inter_unique (hC : Crit z) {i j i' j' : Fin n} (h : Inter z (cl z) i j)
    (h' : Inter z (cl z) i' j') (hi : cl z i' = cl z i) (hj : cl z j' = cl z j) :
    i' = i ∧ j' = j := by
  have hp := radius_pos hC.opt
  by_cases hq : cpt z i j = cpt z i' j'
  · constructor
    · rcases cpt_inj hC.opt.1 hp h.1 h'.1 hq with e | e
      · exact e
      · exact absurd (hi.symm.trans (by rw [e])) h.2
    · rcases cpt_inj hC.opt.1 hp h.1 h'.1.symm (by rw [hq, cpt_comm]) with e | e
      · exact absurd (by rw [← hj, e]) h.2
      · exact e
  · exfalso
    obtain ⟨w, hw, hne⟩ := inter_ne h
    refine hne (sub_eq_zero.1 (zero_of_two hq ?_ ?_))
    · rw [map_sub, fld_contact hC hw h.1, sub_self]
    · rw [← fld_cl hi hw, ← fld_cl hj hw, map_sub, fld_contact hC hw h'.1, sub_self]

end Disks
