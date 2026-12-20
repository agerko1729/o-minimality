module

public import PeriodRationalHodge.Comparison

@[expose] public section

/-!
# Comparison and monodromy for a supplied rational mixed Hodge structure
-/

noncomputable section

open Set Filter Function Module
open scoped Classical Topology

namespace SharpPeriods.RationalHodge

open CategoryTheory AlgebraicGeometry GeometricPeriods GeometricComparison HodgeBundles
open Hodge.Decomposition MixedComparison
open scoped Schemes

structure Claims : Prop where
  comparison : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ}
    {depth : Fin l → ℕ} (D : Image P) (B : Bifiltered D.F depth) (d : ℤ)
    (m : Graded D.identify B), AlgebraicBundle.RegularSingular D.F → RationalData (data m) →
    Conclusion (data m) ∧ ∃! A : D.M ≅ (GeometricGlobal.image P d).M, Carries D B d m A
  grade : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (U T : Submodule ℂ V)
    (e : U ≤ T) (h : Hodge.Full L) (u : Rational L U) (t : Rational L T),
    Hodge.Full (graded U T L) ∧ fractions (graded U T L) = graded U T (fractions L) ∧
    ∀ x : T, conjugate h x.val = (conjugate (quotient h T t).1 x).val ∧
      conjugate (full_grade U T e h u t) ((low U T).mkQ x) =
        (low U T).mkQ (conjugate (quotient h T t).1 x)
  real : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (h : Hodge.Full L),
    (∃! f : Anti V V, Fixes L f) ∧ Involutive (conjugate h) ∧ Fixes (fractions L) (conjugate h)
  comparisonMaps : MixedGlobal.Claims

theorem verified : Claims where
  comparison := fun D B d m => comparison D B d m
  grade := fun U T e h u t => ⟨full_grade U T e h u t,frac_grade U T _,
    fun x => ⟨restricts h T t x,induces h U T e u t x⟩⟩
  real := fun h => ⟨real_structure h,involution h,fractions_fixed h⟩
  comparisonMaps := MixedGlobal.verified

end SharpPeriods.RationalHodge
