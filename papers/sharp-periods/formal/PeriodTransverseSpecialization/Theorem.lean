module

public import PeriodTransverseSpecialization.Direct

@[expose] public section

/-!
# Smooth-divisor specialization and the actual geometric restriction
-/

namespace SharpPeriods.TransverseSpecialization

open Set Function SpecializationRelative SpecializationPiece

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicBundle HodgeBundles GeometricPeriods
open scoped AlgebraicGeometry Schemes
structure Claims : Prop where
  specialization : SpecializationComparison.Claims
  affine : ∀ (R S M : Type) [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    [Algebra.Smooth ℂ R] [Algebra.Smooth ℂ S] (p : R →ₐ[ℂ] S) (g : R) (T : Divisor p g)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    (F : FormalConnection.Flat R M), Transverse g ∧
    Comparison T F (SpecializationAffine.canonical g F) ∧
      N (SpecializationAffine.canonical g F) 1 = 0 ∧
      ∀ a : ℚ,a<1 → Subsingleton (Piece (SpecializationAffine.canonical g F) a)
  geometric : ∀ (X Y : Schemes.Space) [Smooth X.hom] [Smooth Y.hom]
    (f : X ⟶ Y) (P : Pair Y) (Q : Pair X) (C : GeometricComparison.Compatible P Q f)
    (D : Image P) (E : Image Q), Rational E.F → RegularSingular D.F → Geometric f C D E
  global : ∀ (X Y : Schemes.Space) [Smooth X.hom] [Smooth Y.hom]
    (f : X ⟶ Y) (P : Pair Y) (Q : Pair X) (C : GeometricComparison.Compatible P Q f)
    (a b : ℤ),Geometric f C (GeometricGlobal.image P a) (GeometricGlobal.image Q b)
  direct : ∀ (Y : Schemes.Space) [Smooth Y.hom] (V : Op Y) (P : Pair Y) (D : Image P)
    (g : Op.ring V) (A : KM (D.F.affine V) g) {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth)
    (d : Derivation ℂ (Op.ring V) (Op.ring V)) (c : Op.ring V),d g=1+c*g → Direct V D A B d

theorem verified : Claims where
  specialization := SpecializationComparison.verified
  affine _ _ _ _ _ _ _ _ _ _ _ T _ _ _ _ F := ⟨T.transverse,canonical T F⟩
  geometric _ _ _ _ f _ _ C D E := geometric f C D E
  global _ _ _ _ f _ _ C := global f C
  direct _ _ V _ D _ A _ _ B d _ := direct V D A B d

end
end SharpPeriods.TransverseSpecialization
