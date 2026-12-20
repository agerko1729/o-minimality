module

public import PeriodRationalHodge.Local

@[expose] public section

/-!
# Integral and rational structures on the graded local systems
-/

noncomputable section

open Set Filter Function Module
open scoped Classical Topology

namespace SharpPeriods.RationalHodge

open CategoryTheory AlgebraicGeometry GeometricPeriods GeometricComparison HodgeBundles
open Hodge.Decomposition MixedComparison
open scoped Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {depth : Fin l → ℕ}
  {D : Image P} {B : Bifiltered D.F depth} (z : Data P depth)

abbrev Z (x : Schemes.Point S) (i : Fin l) : Set (z.1.grade x i) :=
  graded (z.1.W x i.castSucc) (z.1.high x i) (P.lattice.carrier x)

abbrev Q (x : Schemes.Point S) (i : Fin l) : Set (z.1.grade x i) :=
  graded (z.1.W x i.castSucc) (z.1.high x i) (fractions (P.lattice.carrier x))

structure Weights : Prop where
  le : ∀ x (i : Fin l), z.1.W x i.castSucc ≤ z.1.high x i
  parallel : ∀ i, Hodge.Parallel P.germs (fun x v => v ∈ z.1.W x i)

theorem weights (m : Graded D.identify B) : Weights (data m) :=
  ⟨fun x i => Part.le_space D.identify _ _ (B.increases i) x,
   fun i => Map.parallel (B.stable i) D.identify⟩

/-- The three rationality conditions on a supplied graded-polarizable mixed structure. -/
structure RationalData : Prop where
  rational : ∀ x i, Rational (fractions (P.lattice.carrier x)) (z.1.W x i)
  conjugation : ∀ x i, Fixes (Q z x i) (z.2.H x i).conjugate
  values : ∀ x i, ∀ a ∈ Q z x i, ∀ b ∈ Q z x i, ∃ c : ℚ, (z.2.H x i).B a b = (c : ℂ)

theorem fraction_eq (x : Schemes.Point S) (i : Fin l) : fractions (Z z x i) = Q z x i :=
  frac_grade _ _ _

variable {z} (w : Weights z) (r : RationalData z)
include r

theorem defined (x : Schemes.Point S) (i : Fin (l+1)) : Rational (P.lattice.carrier x) (z.1.W x i) :=
  (rational_iff _ _).mpr (r.rational x i)

include w

theorem full (x : Schemes.Point S) (i : Fin l) : Hodge.Full (Z z x i) :=
  full_grade _ _ (w.le x i) (P.lattice.full x) (defined r x i.castSucc) (defined r x i.succ)

theorem unique (x : Schemes.Point S) (i : Fin l) :
    (z.2.H x i).conjugate = conjugate (full w r x i) := by
  refine (real_structure (full w r x i)).choose_spec.2 _ fun a ha => ?_
  exact r.conjugation x i a ((fraction_eq z x i) ▸ integral _ ha)

end SharpPeriods.RationalHodge
