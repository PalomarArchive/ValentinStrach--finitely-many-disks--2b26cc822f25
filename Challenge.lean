/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Discs with free radii in the unit square: statements

`n` discs of nonnegative radii lie in the unit square without overlapping, and the sum of their
radii is as large as possible. The configuration is labelled: centres and radii are recorded for
each `i : Fin n`. No quotient by the symmetries of the square or by relabelling is taken.

* `optimal_nonempty`: there is always an optimal configuration;
* `finite_optimal`: for three discs or more there are finitely many optimal configurations;
* `infinite_optimal_iff_two`: two discs are the only case with infinitely many;
* `contacts_optimal`: for three discs or more every optimal configuration has `3 n` or `3 n + 1`
  contacts;
* `radius_pos`: in an optimal configuration every radius is positive;
* `infinite_optimal_iff`: there are infinitely many optimal configurations if and only if some
  nondegenerate segment consists of optimal configurations.

Finiteness is not uniqueness: nothing is said about the number of optimal configurations.
-/

@[expose] public section

open Set

namespace Disks

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `n` labelled discs: a centre and a radius for each. -/
abbrev Config (n : ℕ) := Fin n → Plane × ℝ

/-- The discs have nonnegative radii, lie in the unit square, and
the centres of any two differently indexed discs are at distance at least the sum of their radii. -/
structure Feasible {n : ℕ} (z : Config n) : Prop where
  radius_nonneg : ∀ i, 0 ≤ (z i).2
  low : ∀ i k, (z i).2 ≤ (z i).1 k
  high : ∀ i k, (z i).1 k ≤ 1 - (z i).2
  apart : ∀ i j, i ≠ j → (z i).2 + (z j).2 ≤ dist (z i).1 (z j).1

/-- The sum of the radii. -/
def total {n : ℕ} (z : Config n) : ℝ := ∑ i, (z i).2

/-- The configurations with the largest sum of radii. -/
def Optimal (n : ℕ) : Set (Config n) :=
  {z | Feasible z ∧ ∀ w : Config n, Feasible w → total w ≤ total z}

/-- The sides of the square: a coordinate, and `false` for `0`, `true` for `1`. -/
abbrev Side := Fin 2 × Bool

/-- Disc `i` touches the side `s`. -/
def Touch {n : ℕ} (z : Config n) (i : Fin n) (s : Side) : Prop :=
  (z i).1 s.1 = if s.2 then 1 - (z i).2 else (z i).2

/-- Discs `i` and `j` are tangent. -/
def Tan {n : ℕ} (z : Config n) (i j : Fin n) : Prop := i ≠ j ∧ dist (z i).1 (z j).1 = (z i).2 + (z j).2

open Classical in
/-- Number of contacts: tangent pairs of discs, and pairs of a disc and a side which touch. -/
noncomputable def contacts {n : ℕ} (z : Config n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ Tan z p.1 p.2).card
    + (Finset.univ.filter fun p : Fin n × Side => Touch z p.1 p.2).card

/-- In an optimal configuration all the radii are positive. -/
theorem radius_pos {n : ℕ} {z : Config n} (hz : z ∈ Optimal n) (i : Fin n) : 0 < (z i).2 := by
  sorry

/-- Infinitely many optimal configurations if and only if a whole segment of them. -/
theorem infinite_optimal_iff (n : ℕ) :
    (Optimal n).Infinite ↔ ∃ z v : Config n, v ≠ 0 ∧ ∃ ε > (0 : ℝ),
      ∀ t ∈ Icc (0 : ℝ) ε, z + t • v ∈ Optimal n := by
  sorry

/-- There is an optimal configuration. -/
theorem optimal_nonempty (n : ℕ) : (Optimal n).Nonempty := by
  sorry

/-- For three discs or more there are only finitely many optimal configurations. -/
theorem finite_optimal {n : ℕ} (h3 : 3 ≤ n) : (Optimal n).Finite := by
  sorry

/-- Two discs are the only case with infinitely many optimal configurations. -/
theorem infinite_optimal_iff_two (n : ℕ) : (Optimal n).Infinite ↔ n = 2 := by
  sorry

/-- For three discs or more, every optimal configuration has `3 n` or `3 n + 1` contacts. -/
theorem contacts_optimal {n : ℕ} (h3 : 3 ≤ n) {z : Config n} (hz : z ∈ Optimal n) :
    contacts z = 3 * n ∨ contacts z = 3 * n + 1 := by
  sorry

end Disks
