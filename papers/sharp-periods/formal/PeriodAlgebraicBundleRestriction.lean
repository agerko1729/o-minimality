module

public import PeriodAlgebraicBundleRestriction.Morphism
public import PeriodGeometricComparison.Transport

@[expose] public section

/-! # Pulling sections between geometric realizations with compatible Betti identifications -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRestriction

open AlgebraicBundle CategoryTheory AlgebraicGeometry GeometricPeriods
open scoped AlgebraicGeometry Schemes
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
    {P : Pair Y} {Q : Pair X} {f : X ⟶ Y} (C : GeometricComparison.Compatible P Q f)
    (D : Image P) (E : Image Q) {V : Y.left.Opens} {U : X.left.Opens}
def PeriodsAgree (s : Γ(D.M,V)) (t : Γ(E.M,U)) :=
  ∀ x,Schemes.origin x ∈ U → ∀ b : Q.cycles x,
    E.period t x b = D.period s (Schemes.along f x) (C.toCycle x b)
theorem agrees_iff (s : Γ(D.M,V)) (t : Γ(E.M,U)) :
    PeriodsAgree C D E s t ↔ Represents f (C.identifies D E) s t := by
  have ei (x : Schemes.Point X) (a : Q.cycles x) :
      (C.identifies D E).equiv x (E.dual x a) = D.dual _ (C.toCycle x a) := by
    change D.dual _ (C.toCycle x ((E.dual x).symm (E.dual x a))) = _
    rw [LinearEquiv.symm_apply_apply]
  constructor
  · intro h x hx v
    obtain ⟨a,rfl⟩ := (E.dual x).surjective v
    rw [ei,E.eval,D.eval,h x hx a]
  intro h x hx a
  rw [← E.eval,← D.eval,← ei,h x hx]
theorem periods (hE : Rational E.F) (hD : RegularSingular D.F)
    (h : U≤f.left ⁻¹ᵁ V) (s : Γ(D.M,V)) : ∃! t : Γ(E.M,U),PeriodsAgree C D E s t := by
  simp only [agrees_iff];exact restriction f (C.identifies D E) hE hD h s

end SharpPeriods.AlgebraicBundleRestriction


end

/-! ## Canonical comparison of algebraic sections under arbitrary scheme morphisms -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRestriction

open AlgebraicBundle CategoryTheory AlgebraicGeometry GeometricPeriods
open scoped AlgebraicGeometry Schemes
structure Claims : Prop where
  same : ∀ (X : Schemes.Space) [Smooth X.hom] (P : Pair X) (D E : Image P),
    Rational D.F → RegularSingular E.F → ∃! a : E.M ≅ D.M,Matches D E a
  sections : ∀ (X Y : Schemes.Space) [Smooth X.hom] [Smooth Y.hom]
    (M : X.left.Modules) (N : Y.left.Modules)
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
    (F : Connection M) (G : Connection N) (f : X ⟶ Y)
    (e : ArithmeticPullback.Identifies F G id (Schemes.along f)),
    Rational F → RegularSingular G →
    (∃! p,Realizes f e p) ∧
    (∀ (U : X.left.Opens) (V : Y.left.Opens),U≤f.left ⁻¹ᵁ V → ∀ s : Γ(N,V),∃! t : Γ(M,U),Represents f e s t)
  compatible : ∀ {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
    {P : Pair Y} {Q : Pair X} {f : X ⟶ Y} (C : GeometricComparison.Compatible P Q f)
    (D : Image P) (E : Image Q),Rational E.F → RegularSingular D.F →
    ∀ (U : X.left.Opens) (V : Y.left.Opens),U≤f.left ⁻¹ᵁ V →
      ∀ s : Γ(D.M,V),∃! t : Γ(E.M,U),PeriodsAgree C D E s t

theorem verified : Claims where
  same _ _ _ D E := geometric D E
  sections _ _ _ _ _ _ _ _ _ _ _ _ f e hF hG :=
    ⟨morphism f e hF hG,fun _ _ h s => restriction f e hF hG h s⟩
  compatible C D E hE hD _ _ h s := periods C D E hE hD h s

end SharpPeriods.AlgebraicBundleRestriction
