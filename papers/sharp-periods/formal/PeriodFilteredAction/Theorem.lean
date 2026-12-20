module

public import PeriodFilteredAction.Modules
public import PeriodMixedGlobal.Theorem
public import PeriodSpecializationCategory.Theorem

@[expose] public section

/-!
# Closed filtered and analytic comparison certificate
-/

namespace SharpPeriods.FilteredAction

open Set Function AlgebraicBundle AlgebraicBundleAction

set_option autoImplicit false

noncomputable section

/-!
## Specialization and comparison for filtered left differential modules
-/

section dCmp

open CategoryTheory AlgebraicGeometry HodgeBundles GeometricPeriods
open scoped Classical AlgebraicGeometry Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (d : ℤ)
variable (L : DModule D.M) (e : L.connection = D.F) {l : ℕ} {depth : Fin l → ℕ}
  (B : FilteredLeft L depth) (t : Hodge.Decomposition.Graded D.identify (underlying L e B))
def Carries (A : D.M ≅ (GeometricGlobal.image P d).M) : Prop :=
  let E := GeometricGlobal.image P d
  Isomorphism (lift E.F) L A ∧ MixedGlobal.Carries D d (underlying L e B) t A ∧
    ∃ T : FilteredLeft (lift E.F) depth, T.shift = B.shift ∧
      let U := underlying _ (AlgebraicBundleAction.underlying E.F) T
      MixedComparison.Preserves (underlying L e B) U A ∧
        ∃! s : Hodge.Decomposition.Graded E.identify U, MixedComparison.data s = MixedComparison.data t

theorem canonical (hr : RegularSingular D.F) :
    (GeometricGlobal.image P d).Graded ∧ ∃! A, Carries D d L e B t A := by
  obtain ⟨hg,A,hA,hu⟩ := MixedGlobal.canonical D d (underlying L e B) t hr
  have hL : lift D.F = L := AlgebraicBundleAction.unique ((AlgebraicBundleAction.underlying _).trans e.symm)
  refine ⟨hg,A,⟨hL ▸ hA.1.2,hA,?_⟩,fun b hb => hu b hb.2.1⟩
  obtain ⟨U,hU,hb,ht⟩ := hA.2.1.2.2
  exact ⟨left U,hU,hb,ht⟩

theorem specialization {C : SpecializationCategory.Family} (H : SpecializationCategory.Operations C)
    (h : SpecializationCategory.Supported C L.connection) :
    (GeometricGlobal.image P d).Graded ∧ ∃! A, Carries D d L e B t A :=
  canonical D d L e B t (GeometricComparison.singular D (e ▸ h.rational H))

end dCmp

/-!
## Closed filtered and analytic comparison certificate
-/

section dTheorem

open CategoryTheory AlgebraicGeometry HodgeBundles GeometricPeriods
open scoped Classical AlgebraicGeometry Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (d : ℤ)
variable (L : DModule D.M) (e : L.connection = D.F) {l : ℕ} {depth : Fin l → ℕ}
  (B : FilteredLeft L depth) (t : Hodge.Decomposition.Graded D.identify (underlying L e B))
def Compared : Prop := ∀ (l : ℕ) (depth : Fin l → ℕ) (B : FilteredLeft L depth)
    (t : Hodge.Decomposition.Graded D.identify (underlying L e B)),
    (GeometricGlobal.image P d).Graded ∧ ∃! A, Carries D d L e B t A

structure Claims : Prop where
  order : ∀ (K : Type) [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K] (n : ℕ) (P : Operators.ring K),
    Operators.Order (n+1) P.val ↔ (standard K).Size (n+1) P
  regular : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (d : ℤ)
    (L : DModule D.M) (e : L.connection = D.F), RegularSingular D.F → Compared D d L e
  specialization : ∀ {C : SpecializationCategory.Family}, SpecializationCategory.Operations C →
    ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (d : ℤ)
      (L : DModule D.M) (e : L.connection = D.F), SpecializationCategory.Supported C L.connection → Compared D d L e
  mixed : MixedGlobal.Claims
  strata : SpecializationCategory.Claims

theorem verified : Claims where
  order _ _ _ _ := order_iff
  regular D d L e h _ _ B t := canonical D d L e B t h
  specialization H _ _ _ D d L e h _ _ B t := specialization D d L e B t H h
  mixed := MixedGlobal.verified
  strata := SpecializationCategory.verified

end dTheorem

end
end SharpPeriods.FilteredAction
