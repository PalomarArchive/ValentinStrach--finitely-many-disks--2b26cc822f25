# For specialist readers

`finitely-many-disks.pdf` (8 pages) claims: for `n >= 3` discs with free radii in the unit square, the sum of the radii has only finitely many maximisers (labelled configurations). **Status: produced with AI; proved in Lean 4 for global maxima; on paper only for local maxima (Theorem 3); not yet read by a mathematician.** Uniqueness is not claimed.

With the formal proof, the first thing to check is the meaning of the statements: `Challenge.lean` (about 100 lines) holds all the definitions and the six theorems. Theorem 3 of the note, on local maxima, and section 8 are proved on paper only.

The proof in six steps:

1. Infinitely many maximisers give a segment of maximisers (convex constraints). Section 2.
2. At a flexible maximiser with the fewest contacts, every admissible first-order motion keeps all contacts, and moves each disc by an infinitesimal homothety; two such fields agree at the contact point. Section 2.
3. Three mutually tangent discs, or two tangent discs on one side, share one field. Section 3.
4. Discs with the same field form clusters. A triangulation containing the contact graph bounds the number of interfaces between clusters. Section 5, Lemma 9.
5. Inserting clusters one at a time bounds the dimension of the motions. Only one pattern survives: two clusters at opposite corners and one interface. Section 6.
6. That pattern is not optimal: replace a pocket disc. Lemma 10.

Steps 1 to 6 are all in Lean, with a regular triangulation instead of a topological completion. The delicate points of the paper proof, for Theorem 3 in particular:

- (M), section 2: minimality of the number of contacts among flexible maximisers in a small ball.
- Lemma 9: the claim that each cluster on a side contributes two sides of edges in bad faces, and that different clusters use different edges.
- Section 6, "exactly one interface": equality in Lemma 8 at every insertion.
- Section 6, the reading of the two quadrilaterals and the passage back from the contracted graph to the square.

Questions:

1. Is the finiteness theorem, or the exclusion of flexible optima by such fields, already known? The closest works we found are Mr.He, *Contact recovery and the optimum for twenty-six disks in a square* (preprint, 15 December 2026, https://github.com/hezizhan132-collab/circle26), which treats selected optima only, and Connelly and Zhang, *Rigidity of circle packings with flexible radii* (Discrete Comput. Geom. 74, 2025).
2. Is there a shorter proof, for instance from inversive rigidity of planar disc packings?
3. For which convex containers does the argument survive?
