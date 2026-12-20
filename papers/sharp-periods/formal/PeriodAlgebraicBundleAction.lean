module

public import PeriodAlgebraicBundleAction.Sheaf

@[expose] public section

/-! # All left differential operators on a smooth complex scheme -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAction

open AlgebraicBundle CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry Schemes
variable {X : Schemes.Space} {M N : X.left.Modules}

def Claims : Prop :=
  (∀ (K L : Type) [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K] [Ring L] (T : Algebraic K L),
    ∃! g,T.Extends g) ∧
  (∀ (X : Schemes.Space) [Smooth X.hom] (M : X.left.Modules),Bijective (DModule.connection (M := M))) ∧
  (∀ (X : Schemes.Space) [Smooth X.hom] (M N : X.left.Modules) (P : DModule M) (Q : DModule N)
    (f : N ⟶ M),Linear P Q f ↔ Flat P.connection Q.connection f) ∧
  (∀ (X : Schemes.Space) [Smooth X.hom] (M N : X.left.Modules) (F : Connection M) (G : Connection N)
    (P : (N ≅ M) → Prop),
    (∃! e,P e ∧ Isomorphism (lift F) (lift G) e) ↔ (∃! e,P e ∧ Flat F G e.hom ∧ Flat G F e.inv))

theorem verified : Claims := by
  refine ⟨?_,?_,?_,?_⟩
  · intro K L _ _ _ _ T;exact T.universal
  · intro X _ M;exact (equivalence M).bijective
  · intro X _ M N P Q f;exact linear_iff P Q f
  · intro X _ M N F G P;exact uniquely F G P

end SharpPeriods.AlgebraicBundleAction
