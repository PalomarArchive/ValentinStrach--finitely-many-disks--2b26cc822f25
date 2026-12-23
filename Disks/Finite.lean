/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Disks.Clusters
public import Disks.Quad

/-!
# Finitely many optimal configurations for three discs or more
-/

@[expose] public section


open Finset Module

set_option linter.unusedSectionVars false

namespace Disks

variable {n : ℕ} {z : Config n}

/-! ### Reflection of the square -/

/-- Reflection of the second coordinate. -/
noncomputable def rf (z : Config n) : Config n := fun i => (!₂[(z i).1 0, 1 - (z i).1 1], (z i).2)

theorem rf_0 (z : Config n) (i : Fin n) : (rf z i).1 0 = (z i).1 0 := by simp [rf]
theorem rf_1 (z : Config n) (i : Fin n) : (rf z i).1 1 = 1 - (z i).1 1 := by simp [rf]
theorem rf_r (z : Config n) (i : Fin n) : (rf z i).2 = (z i).2 := rfl

theorem rf_dist (z : Config n) (i j : Fin n) :
    dist (rf z i).1 (rf z j).1 = dist (z i).1 (z j).1 := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, dist_sq, dist_sq, rf_0, rf_0, rf_1, rf_1]
  ring

theorem rf_rf (z : Config n) : rf (rf z) = z := by
  funext i
  refine Prod.ext ?_ rfl
  ext k; fin_cases k
  · exact (rf_0 _ i).trans (rf_0 z i)
  · exact (rf_1 _ i).trans (by rw [rf_1, sub_sub_cancel]; rfl)

theorem rf_total (z : Config n) : total (rf z) = total z := rfl

theorem Feasible.rf (h : Feasible z) : Feasible (rf z) := by
  refine ⟨h.radius_nonneg, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [rf_0]; exact h.low i 0
    · rw [rf_1, rf_r]; linarith [h.high i 1]
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [rf_0]; exact h.high i 0
    · rw [rf_1, rf_r]; linarith [h.low i 1]
  · rw [rf_dist]; exact h.apart i j hij

theorem rf_opt (h : z ∈ Optimal n) : rf z ∈ Optimal n :=
  ⟨h.1.rf, fun w hw => by rw [← rf_total w]; exact h.2 _ hw.rf⟩

/-- Reflection of the sides. -/
def fs (s : Side) : Side := if s.1 = 0 then s else (s.1, !s.2)

theorem fs_fs : ∀ s, fs (fs s) = s := by decide
theorem fs_fst : ∀ s, (fs s).1 = s.1 := by decide

theorem rf_tan {i j : Fin n} : Tan (rf z) i j ↔ Tan z i j := by
  unfold Tan; rw [rf_dist]; rfl

theorem rf_touch {i : Fin n} {s : Side} : Touch (rf z) i s ↔ Touch z i (fs s) := by
  obtain ⟨k, b⟩ := s
  fin_cases k
  · show (rf z i).1 0 = _ ↔ (z i).1 0 = _
    rw [rf_0]; rfl
  · show (rf z i).1 1 = _ ↔ (z i).1 1 = _
    rw [rf_1]
    cases b <;> simp [fs, rf_r] <;> (constructor <;> intro h <;> linarith)

/-- Reflection of the vertices. -/
def fv : Vx n → Vx n
  | .inl i => .inl i
  | .inr s => .inr (fs s)

theorem rf_adj {p q : Vx n} : (CG (rf z)).Adj p q ↔ (CG z).Adj (fv p) (fv q) := by
  rcases p with i | s <;> rcases q with j | t
  · exact rf_tan
  · exact rf_touch
  · exact rf_touch
  · show s.1 ≠ t.1 ↔ (fs s).1 ≠ (fs t).1
    rw [fs_fst, fs_fst]

theorem rf_contacts (z : Config n) : contacts (rf z) = contacts z := by
  classical
  unfold contacts
  congr 1
  · simp only [rf_tan]
  · refine card_bij (fun p _ => (p.1, fs p.2)) ?_ ?_ ?_
    · intro p hp
      simpa [rf_touch] using hp
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by rw [← fs_fs p.2, h.2, fs_fs])
    · intro p hp
      refine ⟨(p.1, fs p.2), ?_, by simp [fs_fs]⟩
      simpa [rf_touch, fs_fs] using hp

/-! ### Ranks -/

/-- The normal equation of a contact between two discs. -/
def nd (z : Config n) (i j : Fin n) : Config n →ₗ[ℝ] ℝ where
  toFun w := ((z i).2 + (z j).2) * ((w i).2 + (w j).2) - dotp ((z i).1 - (z j).1) ((w i).1 - (w j).1)
  map_add' u v := by simp [dotp]; ring
  map_smul' c u := by simp [dotp]; ring

/-- The equation of a contact with a side. -/
def ns (n : ℕ) (i : Fin n) (s : Side) : Config n →ₗ[ℝ] ℝ where
  toFun w := (w i).2 - if s.2 then -(w i).1 s.1 else (w i).1 s.1
  map_add' u v := by split_ifs <;> simp <;> ring
  map_smul' c u := by split_ifs <;> simp <;> ring

theorem finrank_config (n : ℕ) : finrank ℝ (Config n) = 3 * n := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_prod]; ring

theorem rank_contacts (z : Config n) : 3 * n ≤ finrank ℝ (N z) + contacts z := by
  classical
  have := rank_ker (V := Config n)
    (ι := {p : Fin n × Fin n // p.1 < p.2 ∧ Tan z p.1 p.2} ⊕ {p : Fin n × Side // Touch z p.1 p.2})
    (Sum.elim (fun p => nd z p.1.1 p.1.2) fun p => ns n p.1.1 p.1.2) (N z) (by
      intro w hw
      have lt : ∀ i j, i < j → Tan z i j → ((z i).2 + (z j).2) * ((w i).2 + (w j).2)
          = dotp ((z i).1 - (z j).1) ((w i).1 - (w j).1) := fun i j h h' =>
        sub_eq_zero.1 (hw (.inl ⟨(i, j), h, h'⟩))
      refine ⟨fun i j h => ?_, fun i s h => sub_eq_zero.1 (hw (.inr ⟨(i, s), h⟩))⟩
      rcases lt_or_gt_of_ne h.1 with l | l
      · exact lt i j l h
      · have := lt j i l h.symm
        simp only [dotp, PiLp.sub_apply] at this ⊢
        linarith)
  rw [finrank_config, Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype] at this
  unfold contacts
  omega

/-- The motion given by one field for each cluster. -/
noncomputable def mot (z : Config n) : (Cl z → Fld) →ₗ[ℝ] Config n where
  toFun f i := ((f (cl z i)).1 • (z i).1 + (f (cl z i)).2, (f (cl z i)).1 * (z i).2)
  map_add' f g := by
    funext i
    refine Prod.ext ?_ ?_
    · simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; module
    · simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring
  map_smul' c f := by
    funext i
    refine Prod.ext ?_ ?_
    · simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; module
    · simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]; ring

theorem mot_r (f : Cl z → Fld) (i : Fin n) : (mot z f i).2 = (f (cl z i)).1 * (z i).2 := rfl
theorem mot_c (f : Cl z → Fld) (i : Fin n) (k : Fin 2) :
    (mot z f i).1 k = (f (cl z i)).1 * (z i).1 k + (f (cl z i)).2 k := by simp [mot]

theorem fld_mot (hp : ∀ i, 0 < (z i).2) (f : Cl z → Fld) (i : Fin n) :
    fld z i (mot z f) = f (cl z i) := by
  have h : (mot z f i).2 / (z i).2 = (f (cl z i)).1 := by
    rw [mot_r]; exact mul_div_cancel_right₀ _ (hp i).ne'
  refine Prod.ext (by rw [fld_fst, h]) ?_
  ext k
  rw [fld_snd, h, mot_c]; ring

/-- At most three sides which give the same constraints. -/
noncomputable def sd3 (z : Config n) (x : Cl z) : Finset Side :=
  if (sdc z x).card ≤ 3 then sdc z x else (sdc z x).erase (1, true)

theorem sd3_card (x : Cl z) : (sd3 z x).card ≤ min (sdc z x).card 3 := by
  unfold sd3
  have h4 : (sdc z x).card ≤ 4 := (card_le_univ _).trans (by simp [Side])
  split_ifs with h
  · omega
  · have : (sdc z x).card = 4 := by omega
    have : sdc z x = univ := by rw [← card_eq_iff_eq_univ]; simpa [Side] using this
    rw [this]; decide

theorem sd3_span {x : Cl z} {f : Fld} (h : ∀ s ∈ sd3 z x, sd s f = 0) {s : Side}
    (hs : s ∈ sdc z x) : sd s f = 0 := by
  unfold sd3 at h
  split_ifs at h with h'
  · exact h s hs
  · rw [three_sides (S := (sdc z x).erase (1, true)) (by
      have := pred_card_le_card_erase (s := sdc z x) (a := (1, true)); omega) h, map_zero]

open Classical in
theorem card_inter (z : Config n) :
    (univ.filter fun p : Fin n × Fin n => Inter z (cl z) p.1 p.2).card
      = 2 * (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ Inter z (cl z) p.1 p.2).card := by
  set X := univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ Inter z (cl z) p.1 p.2
  have : (univ.filter fun p : Fin n × Fin n => Inter z (cl z) p.1 p.2)
      = X ∪ X.image Prod.swap := by
    ext ⟨i, j⟩
    simp only [X, mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · intro h
      rcases lt_or_gt_of_ne h.1.1 with l | l
      · exact .inl ⟨l, h⟩
      · exact .inr ⟨j, i, ⟨l, h.symm⟩, rfl, rfl⟩
    · rintro (h | ⟨a, b, h, rfl, rfl⟩)
      · exact h.2
      · exact h.2.symm
  rw [this, card_union_of_disjoint, card_image_of_injective _ Prod.swap_injective]
  · ring
  · rw [disjoint_left]
    intro p hp hp'
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp'
    have a := (mem_filter.1 hp).2.1
    have b := (mem_filter.1 hq).2.1
    exact lt_asymm a b

open Classical in
theorem ins_univ (z : Config n) : ins (eI z) univ =
    (univ.filter fun p : Fin n × Fin n => Inter z (cl z) p.1 p.2).card := by
  unfold ins
  rw [card_eq_sum_card_fiberwise (f := fun p : Fin n × Fin n => cl z p.1) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eI]
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and]
  tauto

theorem rank_low (hp : ∀ i, 0 < (z i).2) : 6 * Fintype.card (Cl z) ≤
    2 * finrank ℝ (N z) + ins (eI z) univ + 2 * ∑ x, min (sdc z x).card 3 := by
  classical
  have key := rank_ker (V := Cl z → Fld)
    (ι := {p : Fin n × Fin n // p.1 < p.2 ∧ Inter z (cl z) p.1 p.2} ⊕ Σ x : Cl z, sd3 z x)
    (Sum.elim (fun p => (nd z p.1.1 p.1.2).comp (mot z))
      fun p => (sd p.2.1).comp (LinearMap.proj p.1)) ((N z).comap (mot z)) (by
      intro f hf
      have side : ∀ x, ∀ s ∈ sdc z x, sd s (f x) = 0 := fun x s hs =>
        sd3_span (fun s hs => hf (.inr ⟨x, s, hs⟩)) hs
      have lt : ∀ i j, i < j → Inter z (cl z) i j →
          ((z i).2 + (z j).2) * ((mot z f i).2 + (mot z f j).2)
          = dotp ((z i).1 - (z j).1) ((mot z f i).1 - (mot z f j).1) := fun i j h h' =>
        sub_eq_zero.1 (hf (.inl ⟨(i, j), h, h'⟩))
      refine ⟨fun i j h => ?_, ?_⟩
      · by_cases hc : cl z i = cl z j
        · have s := h.sq
          simp only [dotp, PiLp.sub_apply, mot_c, mot_r, hc]
          linear_combination - (f (cl z j)).1 * s
        · rcases lt_or_gt_of_ne h.1 with l | l
          · exact lt i j l ⟨h, hc⟩
          · have := lt j i l ⟨h.symm, Ne.symm hc⟩
            simp only [dotp, PiLp.sub_apply] at this ⊢
            linarith
      · rintro i ⟨k, b⟩ h
        have := side (cl z i) (k, b) (mem_sdc.2 ⟨i, rfl, h⟩)
        unfold Touch at h
        cases b
        · simp only [Bool.false_eq_true, ite_false] at h ⊢
          rw [sd_false] at this
          rw [mot_r, mot_c, h, this, add_zero]
        · simp only [ite_true] at h ⊢
          rw [sd_true] at this
          rw [mot_r, mot_c, h]
          linear_combination this)
  have inj : finrank ℝ ((N z).comap (mot z)) ≤ finrank ℝ (N z) := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := (mot z).restrict (p := (N z).comap (mot z)) (q := N z) fun x hx => hx) ?_
    rintro ⟨f, hf⟩ ⟨g, hg⟩ e
    have e : mot z f = mot z g := congrArg Subtype.val e
    apply Subtype.ext
    funext x
    obtain ⟨i, rfl⟩ := cl_surj x
    show f (cl z i) = g (cl z i)
    rw [← fld_mot hp f, ← fld_mot hp g, e]
  have dim : finrank ℝ (Cl z → Fld) = 3 * Fintype.card (Cl z) := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_prod]; ring
  have sg : Fintype.card (Σ x : Cl z, sd3 z x) ≤ ∑ x, min (sdc z x).card 3 := by
    rw [Fintype.card_sigma]
    exact sum_le_sum fun x _ => by rw [Fintype.card_coe]; exact sd3_card x
  rw [dim, Fintype.card_sum, Fintype.card_subtype] at key
  rw [ins_univ, card_inter]
  omega

/-- Every cluster with an interface which touches a side has an inner contact at that interface. -/
theorem exists_inner {a : Fin n} (h : (sdc z (cl z a)).Nonempty) : ∃ v, Inner z (cl z) a v := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨i, h1, h2⟩ := mem_sdc.1 hs
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact h1.symm
  cases p with
  | nil => exact ⟨.inr s, h2, fun j hj => by simp at hj⟩
  | @cons _ c _ h' p =>
    refine ⟨.inl c, h'.1, fun j hj => ?_⟩
    cases hj
    exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable h')).symm

theorem count_ok (hC : Crit z) (h1 : ∃ x y : Cl z, x ≠ y) :
    ins (eI z) univ + 2 * (univ.filter fun x => (sdc z x).card ≠ 0).card + 4 * contacts z
      ≤ 12 * n + 4 := by
  classical
  have hp := radius_pos hC.opt
  rw [ins_univ]
  refine (count_main hC.opt.1 hp (noTri hC) (univ.filter fun x => (sdc z x).card ≠ 0) ?_).1
  intro c hc
  have hc : (sdc z c).card ≠ 0 := by simpa using hc
  obtain ⟨y, hy⟩ : ∃ y, y ∉ ({c} : Finset (Cl z)) := by
    obtain ⟨x, y, hxy⟩ := h1
    by_cases e : x = c
    · exact ⟨y, by simpa using fun h => hxy (e.trans h.symm)⟩
    · exact ⟨x, by simpa using e⟩
  obtain ⟨x, hx, hl⟩ := (ins_ok hC).conn {c} (singleton_nonempty _) (by
    intro e; rw [e] at hy; exact hy (mem_univ _))
  rw [sum_singleton] at hl
  obtain ⟨p, hp'⟩ := card_pos.1 hl
  obtain ⟨-, h2, h3⟩ := mem_eP.1 hp'
  refine ⟨p.2, h2, ⟨p.1, h3.symm⟩, exists_inner ?_⟩
  rw [h2]; exact card_pos.1 (Nat.pos_of_ne_zero hc)

/-- All motions which keep the contacts vanish if all the fields do. -/
theorem N_ne (hC : Crit z) : ∃ w ∈ N z, ∃ i, fld z i w ≠ 0 := by
  obtain ⟨w, h0, hw⟩ := hC.ne
  refine ⟨w, hw, ?_⟩
  by_contra hc
  push Not at hc
  exact h0 (funext fun i => fld_eq_zero (radius_pos hC.opt) (hc i))

theorem side_cover (hC : Crit z) (i : Fin n) (s : Side) : ∃ x, s ∈ sdc z x := by
  obtain ⟨j, -, h⟩ := touches hC (radius_pos hC.opt) i s
  exact ⟨cl z j, mem_sdc.2 ⟨j, rfl, h⟩⟩

theorem two_opposite : ∀ S T : Finset Side, S.card = 2 → T.card = 2 → S ∪ T = univ →
    (0, false) ∈ S →
    (S = {(0, false), (1, false)} ∧ T = {(0, true), (1, true)}) ∨
    (S = {(0, false), (1, true)} ∧ T = {(0, true), (1, false)}) ∨
    (S = {(0, false), (0, true)} ∧ T = {(1, false), (1, true)}) := by decide

/-- The case of two clusters which touch two sides each. -/
theorem two_false (hC : Crit z) (h3 : 3 ≤ n) (hc : 3 * n ≤ contacts z + 1) {x y : Cl z}
    (hU : (univ : Finset (Cl z)) = {x, y}) (hx : (sdc z x).card = 2)
    (hy : (sdc z y).card = 2) (he : eI z x y = 1) (h0 : (0, false) ∈ sdc z x) : False := by
  classical
  have hp := radius_pos hC.opt
  obtain ⟨⟨a, b⟩, hab⟩ := card_eq_one.1 he
  have : (a, b) ∈ eP z x y := by rw [hab]; simp
  obtain ⟨rfl, rfl, hI⟩ := mem_eP.1 this
  simp only at hU hx hy he h0 hab this hI
  have hcl : ∀ i, cl z i = cl z a ∨ cl z i = cl z b := fun i => by
    have : cl z i ∈ (univ : Finset (Cl z)) := mem_univ _
    rw [hU] at this; simpa using this
  have uniq : ∀ i j, Inter z (cl z) i j → (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
    intro i j h
    rcases hcl i with e | e <;> rcases hcl j with e' | e'
    · exact absurd (e.trans e'.symm) h.2
    · exact .inl (inter_unique hC hI h e e')
    · exact .inr (inter_unique hC hI.symm h e e')
    · exact absurd (e.trans e'.symm) h.2
  have cov : sdc z (cl z a) ∪ sdc z (cl z b) = univ := by
    rw [eq_univ_iff_forall]
    intro s
    obtain ⟨c, hs⟩ := side_cover hC a s
    obtain ⟨i, rfl⟩ := cl_surj c
    rcases hcl i with e | e
    · exact mem_union_left _ (e ▸ hs)
    · exact mem_union_right _ (e ▸ hs)
  have ia := exists_inner (z := z) (a := a) (card_pos.1 (by omega))
  have ib := exists_inner (z := z) (a := b) (card_pos.1 (by omega))
  have mem : ∀ i s, Touch z i s → s ∈ sdc z (cl z i) := fun i s h => mem_sdc.2 ⟨i, rfl, h⟩
  rcases two_opposite _ _ hx hy cov h0 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · refine two_clusters_false hC.opt h3 (noTri hC) hI hcl uniq ?_ ia ib hc
    intro i s hs
    have := mem i s hs
    rcases hcl i with e | e <;> rw [e] at this ⊢
    · rw [e1] at this
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> simp
    · rw [e2] at this
      simp only [mem_insert, mem_singleton] at this
      have hne := hI.2.symm
      rcases this with rfl | rfl <;> simp [hne]
  · have I' : ∀ i j, Inter (rf z) (cl z) i j ↔ Inter z (cl z) i j := fun i j => by
      unfold Inter; rw [rf_tan]
    have inn : ∀ i, (∃ v, Inner z (cl z) i v) → ∃ v, Inner (rf z) (cl z) i v := by
      rintro i ⟨v, hv, hv'⟩
      refine ⟨fv v, ?_, fun j hj => ?_⟩
      · rw [rf_adj]
        have : fv (fv v) = v := by
          rcases v with j | s
          · rfl
          · show (Sum.inr (fs (fs s)) : Vx n) = _
            rw [fs_fs]
        rw [this]; exact hv
      · rcases v with k | s
        · exact hv' j hj
        · exact absurd hj (by simp [fv])
    refine two_clusters_false (rf_opt hC.opt) h3 ?_ ((I' a b).2 hI) hcl
      (fun i j h => uniq i j ((I' i j).1 h)) ?_ (inn a ia) (inn b ib) (by rw [rf_contacts]; exact hc)
    · intro i j v h h1 h2
      exact noTri hC i j (fv v) ((I' i j).1 h) (rf_adj.1 h1) (rf_adj.1 h2)
    intro i s hs
    have := mem i _ (rf_touch.1 hs)
    rcases hcl i with e | e <;> rw [e] at this ⊢
    · rw [e1] at this
      have : s.2 = false := by clear hs; revert this; revert s; decide
      simp [this]
    · rw [e2] at this
      have : s.2 = true := by clear hs; revert this; revert s; decide
      simp [this, hI.2.symm]
  · obtain ⟨w, hw, i, hi⟩ := N_ne hC
    have a1 := sd_cl hC (i := a) (s := (0, false)) (by rw [e1]; simp) hw
    have a2 := sd_cl hC (i := a) (s := (0, true)) (by rw [e1]; simp) hw
    have b1 := sd_cl hC (i := b) (s := (1, false)) (by rw [e2]; simp) hw
    have b2 := sd_cl hC (i := b) (s := (1, true)) (by rw [e2]; simp) hw
    have ev := fld_contact hC hw hI.1
    have ev0 := congrArg (fun p : Plane => p 0) ev
    have ev1 := congrArg (fun p : Plane => p 1) ev
    simp only [evl_apply] at ev0 ev1
    rw [sd_false] at a1 b1
    rw [sd_true] at a2 b2
    have ka : (fld z a w).1 = 0 := by linarith
    have kb : (fld z b w).1 = 0 := by linarith
    rw [ka, kb] at ev0 ev1
    have za : fld z a w = 0 := fld_zero_of ka a1 (by linarith)
    have zb : fld z b w = 0 := fld_zero_of kb (by linarith) b1
    rcases hcl i with e | e
    · exact hi ((fld_cl e hw).trans za)
    · exact hi ((fld_cl e hw).trans zb)

theorem no_crit (h3 : 3 ≤ n) (hC : Crit z) : False := by
  classical
  have hp := radius_pos hC.opt
  obtain ⟨w₀, hw₀, i₀, hi₀⟩ := N_ne hC
  have two : ∃ x y : Cl z, x ≠ y := by
    by_contra h
    push Not at h
    refine hi₀ (three_sides (S := univ) (by simp [Side]) fun s _ => sd_cl hC ?_ hw₀)
    obtain ⟨x, hx⟩ := side_cover hC i₀ s
    rwa [h (cl z i₀) x]
  have hd : 1 ≤ finrank ℝ (N z) := by
    by_contra h
    have : N z = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    rw [this, Submodule.mem_bot] at hw₀
    exact hi₀ (by rw [hw₀, map_zero])
  have r := rank_contacts z
  have c := count_ok hC two
  have sides : 4 ≤ ∑ x, (sdc z x).card := by
    have h1 : (univ : Finset Side) ⊆ (univ : Finset (Cl z)).biUnion (sdc z) := fun s _ => by
      obtain ⟨x, hx⟩ := side_cover hC i₀ s
      exact mem_biUnion.2 ⟨x, mem_univ _, hx⟩
    have h2 := card_le_card h1
    have h3 := card_biUnion_le (s := (univ : Finset (Cl z))) (t := sdc z)
    have h4 : (univ : Finset Side).card = 4 := by simp [Side]
    omega
  obtain ⟨x, y, hxy, hU, hx, hy, he, h1⟩ := (ins_ok hC).classify (t := fun x => (sdc z x).card)
    (d := finrank ℝ (N z)) (fun _ => Iff.rfl) hd sides (rank_low hp) (by omega) (by
      rintro -
      have zero : ∀ i, 3 ≤ (sdc z (cl z i)).card → ∀ w ∈ N z, fld z i w = 0 := fun i hi w hw =>
        three_sides hi fun s hs => sd_cl hC hs hw
      constructor
      · refine Submodule.finrank_mono fun w hw => ⟨hw, fun i hi => zero i ?_ w hw⟩
        simpa using hi
      · unfold ins
        refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
        unfold eI
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro p hp'
        obtain ⟨h1, h2, h3⟩ := mem_eP.1 hp'
        obtain ⟨w, hw, hne⟩ := inter_ne h3
        refine hne ?_
        rw [zero p.1 (by rw [h1]; simpa using hx) w hw, zero p.2 (by rw [h2]; simpa using hy) w hw])
    (by
      intro x hx
      obtain ⟨i, rfl⟩ := cl_surj x
      have := rank_step (N z) (KA z {cl z i}) (gen.comp (fld z i)) fun w hw h0 =>
        KA_single hw (two_sides hx.ge (fun s hs => sd_cl hC hs hw) h0)
      rwa [finrank_self] at this)
    (by
      intro x hx
      obtain ⟨i, rfl⟩ := cl_surj x
      obtain ⟨s, hs⟩ := card_pos.1 (show 0 < (sdc z (cl z i)).card by omega)
      have := rank_step (N z) (KA z {cl z i}) (LinearMap.prod
        ((LinearMap.fst ℝ ℝ Plane).comp (fld z i))
        ((sd (1 - s.1, false)).comp (fld z i))) fun w hw h0 => by
          have a : (fld z i w).1 = 0 := congrArg Prod.fst h0
          have b : sd (1 - s.1, false) (fld z i w) = 0 := congrArg Prod.snd h0
          rw [sd_false] at b
          exact KA_single hw (one_side (sd_cl hC hs hw) a b)
      rwa [finrank_prod, finrank_self] at this)
  have hc : 3 * n ≤ contacts z + 1 := by omega
  obtain ⟨u, hu⟩ := side_cover hC i₀ (0, false)
  have : u ∈ (univ : Finset (Cl z)) := mem_univ _
  rw [hU] at this
  simp only [mem_insert, mem_singleton] at this
  rcases this with rfl | rfl
  · exact two_false hC h3 hc hU hx hy he hu
  · exact two_false hC h3 hc (by rw [hU, pair_comm]) hy hx (by rw [(ins_ok hC).symm]; exact he) hu

/-- **For three discs or more there are only finitely many optimal configurations.** -/
theorem finite_optimal {n : ℕ} (h3 : 3 ≤ n) : (Optimal n).Finite := by
  by_contra h
  obtain ⟨z, hC⟩ := exists_crit h
  exact no_crit h3 hC

end Disks
