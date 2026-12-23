# Discs with free radii in a square

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25560930.svg)](https://doi.org/10.5281/zenodo.25560930)

Archived on Zenodo: version 1.0.0, DOI [10.5281/zenodo.25560931](https://doi.org/10.5281/zenodo.25560931); all versions, DOI [10.5281/zenodo.25560930](https://doi.org/10.5281/zenodo.25560930).

`n` non-overlapping discs, with radii of our choice, lie in the unit square, and the sum of their radii is as large as possible. **For three discs or more, there are only finitely many optimal configurations.** Two discs are the only case with infinitely many. Both statements are proved in Lean 4 with Mathlib.

**What is not established.** The classification of flexible *local* maxima is proved on paper only. This work has not been peer reviewed and no mathematician has read it yet. We found no earlier proof of the finiteness theorem, but the search was limited and priority is not claimed (`PRIOR_WORK.md`). The closest work we know, [Mr.He's preprint of 15 December 2026](https://github.com/hezizhan132-collab/circle26), already gives the bound of `3n + 1` contacts and finitely many optimal configurations *of a selected kind* for every `n`; it does not state finiteness of all of them for every `n >= 3`.

| Statement | Support |
|---|---|
| There is an optimal configuration | **Lean** (`Disks.optimal_nonempty`) |
| For `n >= 3` there are only finitely many | proof (note, Theorem 1), **Lean** (`Disks.finite_optimal`) |
| There are infinitely many if and only if `n = 2` | proof, **Lean** (`Disks.infinite_optimal_iff_two`) |
| For `n >= 3`, an optimal configuration has `3n` or `3n + 1` contacts | proof (note, Corollary 2), **Lean** (`Disks.contacts_optimal`) |
| In an optimal configuration every radius is positive | proof, **Lean** (`Disks.radius_pos`) |
| There are infinitely many optimal configurations if and only if some segment consists of optimal configurations | proof, **Lean** (`Disks.infinite_optimal_iff`) |
| For `n != 2`, the same contact counts, and the linearised contact constraints have rank `3n` | proof (note, Corollary 2), **Lean** (`Disks.contacts_optimal_of_ne_two`, `Disks.finrank_quotient_keep`), not in `Challenge.lean` |
| Flexible local maxima are all of one "diagonal" type, and exist for every even `n` | proof on paper (note), numerical checks, **not in Lean** |

Configurations are labelled. Uniqueness of the optimal configuration is not addressed.

Checks: the Lean kernel and `lake comparator` accept the six statements of `Challenge.lean`, with the axioms `propext`, `Classical.choice` and `Quot.sound` only. Codex (OpenAI) compared these statements with the note and rebuilt the project separately; it found no discrepancy. These are checks by software and by AI systems, not a review by a person.

Map of the Lean proof (`Disks/`):

- `Basic`: definitions. `Positive`, `Segment`, `Infinite`, `Two`: positive radii, segments of optima, two discs.
- `Hull`, `Turn`, `Cross`, `Perturb`: regular triangulations of lifted points (faces, rotation around a vertex, number of triangles, crossing paths, general position), without plane topology.
- `Drawing`: every contact is an edge of a regular triangulation. `Count`: contacts, interfaces and bad faces. `Quad`, `Replace`: the two quadrilaterals, and the replacement disc.
- `Motion`, `Rigid`, `Connect`: motions at an optimum with as few contacts as possible, connected contact graph.
- `Fields`, `Clusters`, `Insert`: clusters, their fields, dimensions, case analysis. `Finite`, `Main`: assembly.

- `note/finitely-many-disks.pdf`: the note, with all proofs (8 pages); `note/for-reviewers.md`: a guide for specialists.
- `Challenge.lean`: definitions and statements, to be read on their own. `Solution.lean`, `Disks/`: the proofs.
- `PRIOR_WORK.md`: what was searched and what could not be.

```sh
lake exe cache get   # Mathlib v4.36.0
lake build
lake comparator      # needs bubblewrap
```

Valentin Strach chose the problem, directed the work and proposed the approach by limits of optimal configurations. The rest of the proofs, the Lean code and the text were written by Claude Opus 5.6 (Anthropic). Codex (OpenAI) reviewed the work twice, proposed the replacement disc of Lemma 10 and supplied the Lean proof of the rank and of the contact count for `n != 2`. Licence: Apache 2.0.
