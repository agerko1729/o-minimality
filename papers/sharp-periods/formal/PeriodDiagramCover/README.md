# Simultaneous smooth affine hypercovers

`SharpPeriods.DiagramCover.verified` proves that every finite graded diagram of affine algebras of finite type over the complex numbers admits compatible smooth affine hypercovers through any finite order. All two-step cancellations lift, including for diagrams with nontrivial complex arrow weights.

* `Network.bound` uses the grading to show that each pair of nodes admits only finitely many distinct composites of diagram arrows.
* `Model` resolves a finite family of schemes and all the selected composites. At each stage the filler for a target includes a disjoint copy of the source filler for each arrow to that target. Composition acts by relabeling copies. The identity copy supplies the required subsequence lifting for the matching space.
* `square_aug`, `square_base` and `face_base` relate the simplicial maps to the original diagram over the parameter scheme.
* `cancel` proves formal cancellation in arbitrary complex coefficient modules. The use of actual composite morphisms makes the construction respect equalities that already hold in the algebraic diagram.

The covers give smooth total spaces over the ground field. This construction does not assume that the parameter maps are smooth.
