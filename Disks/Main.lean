/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Disks.Finite
public import Disks.Two

/-!
# Main results

* `optimal_nonempty`: there is always an optimal configuration;
* `finite_optimal`: finitely many optimal configurations for three discs or more;
* `infinite_optimal_iff_two`: two discs are the only case with infinitely many;
* `contacts_optimal`: `3 n` or `3 n + 1` contacts in every optimal configuration, for `n ≥ 3`;
* `contacts_optimal_of_ne_two`, `keep_eq_bot`, `finrank_quotient_keep`: the same count for `n ≠ 2`, and
  the full rank of the linearised contacts. These three statements are not in `Challenge.lean`. They
  follow a complement written by Codex (OpenAI) in its audit of the development.
-/

@[expose] public section


open Finset Module

namespace Disks

/-- There is an optimal configuration. -/
theorem optimal_nonempty (n : ℕ) : (Optimal n).Nonempty := by
  have h0 : Feasible (fun _ => (!₂[1 / 2, 1 / 2], 0) : Config n) := by
    refine ⟨fun i => le_rfl, fun i => ?_, fun i => ?_, fun i j _ => by simp⟩
    · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp
    · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp <;> norm_num
  obtain ⟨z, hz, hm⟩ := (isCompact_feasible n).exists_isMaxOn ⟨_, h0⟩ (totalL n).continuous.continuousOn
  refine ⟨z, hz, fun w hw => ?_⟩
  have := hm hw
  simpa only [Set.mem_ofPred_eq, totalL_apply] using this

theorem finite_optimal_one : (Optimal 1).Finite := by
  let c : Config 1 := fun _ => (!₂[1 / 2, 1 / 2], 1 / 2)
  have hc : Feasible c := by
    refine ⟨fun i => by simp [c], fun i => ?_, fun i => ?_, fun i j h => absurd (Subsingleton.elim i j) h⟩
    · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [c]
    · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [c] <;> norm_num
  refine (Set.finite_singleton c).subset fun z hz => ?_
  have h := hz.2 c hc
  have e : 1 / 2 ≤ (z 0).2 := by simpa [total, c] using h
  have l0 := hz.1.low 0 0; have l1 := hz.1.low 0 1
  have h0 := hz.1.high 0 0; have h1 := hz.1.high 0 1
  rw [Set.mem_singleton_iff]
  funext i
  rw [Subsingleton.elim i 0]
  refine Prod.ext ?_ (by show _ = (1 / 2 : ℝ); linarith)
  ext k; fin_cases k
  · show (z 0).1 0 = 1 / 2; linarith
  · show (z 0).1 1 = 1 / 2; linarith

/-- **Two discs are the only case with infinitely many optimal configurations.** -/
theorem infinite_optimal_iff_two (n : ℕ) : (Optimal n).Infinite ↔ n = 2 := by
  constructor
  · intro h
    by_contra hn
    refine h ?_
    match n, hn with
    | 0, _ => exact Set.toFinite _
    | 1, _ => exact finite_optimal_one
    | 2, hn => exact absurd rfl hn
    | m + 3, _ => exact finite_optimal (by omega)
  · rintro rfl; exact infinite_optimal_two

/-- A nonzero motion which keeps the contacts gives infinitely many optimal configurations. -/
theorem infinite_of_keep {n : ℕ} {z : Config n} (hz : z ∈ Optimal n) {w : Config n} (hw : Keep z w)
    (h0 : w ≠ 0) : (Optimal n).Infinite := by
  have hp := radius_pos hz
  obtain ⟨d, d0, hd⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (cone_ev hz.1 hp hw.cone)
  refine (infinite_optimal_iff n).2 ⟨z, w, h0, d, d0, fun t ht => ⟨hd ht, fun u hu => ?_⟩⟩
  rw [mv_total, hw.total hz hp, mul_zero, add_zero]
  exact hz.2 u hu

/-- **Full rank.** If `n ≠ 2`, no nonzero motion keeps all the contacts of an optimal configuration to
first order. -/
theorem keep_eq_bot {n : ℕ} (h : n ≠ 2) {z : Config n} (hz : z ∈ Optimal n) : N z = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  by_contra hne
  exact h ((infinite_optimal_iff_two n).1 (infinite_of_keep hz hw hne))

/-- If `n ≠ 2`, the linearised contact constraints of an optimal configuration have rank `3 n`: their
common kernel `N z` has codimension `3 n`. -/
theorem finrank_quotient_keep {n : ℕ} (h : n ≠ 2) {z : Config n} (hz : z ∈ Optimal n) :
    finrank ℝ (Config n ⧸ N z) = 3 * n := by
  have H := Submodule.finrank_quotient_add_finrank (N z)
  rwa [finrank_config, (by rw [keep_eq_bot h hz, finrank_bot] : finrank ℝ (N z) = 0),
    Nat.add_zero] at H

/-- **Number of contacts.** If `n ≠ 2`, every optimal configuration has `3 n` or `3 n + 1` contacts. -/
theorem contacts_optimal_of_ne_two {n : ℕ} (h : n ≠ 2) {z : Config n} (hz : z ∈ Optimal n) :
    contacts z = 3 * n ∨ contacts z = 3 * n + 1 := by
  have h1 := (count_main (cl := fun _ => ()) hz.1 (radius_pos hz)
    (fun i j v h => absurd rfl h.2) ∅ (by simp)).2
  have h2 := rank_contacts z
  rw [keep_eq_bot h hz, finrank_bot] at h2
  omega

/-- For three discs or more, every optimal configuration has `3 n` or `3 n + 1` contacts. -/
theorem contacts_optimal {n : ℕ} (h3 : 3 ≤ n) {z : Config n} (hz : z ∈ Optimal n) :
    contacts z = 3 * n ∨ contacts z = 3 * n + 1 :=
  contacts_optimal_of_ne_two (by omega) hz

end Disks
