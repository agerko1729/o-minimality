module

public import PeriodAlgebraicBundleCompare.Affine

@[expose] public section

/-! # Grothendieck comparison for smooth affine complex algebras -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCompare

open AlgebraicBundleSheet
open scoped AffineRings
variable (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
def comparison : (deRham A).H ≃ₗ[ℂ] (singular A).H :=
  LinearEquiv.ofBijective (betti (AffineRings.affine A)) (affine _)

theorem values (E : Emb A) (v) : (tame E).h (comparison A v) = (integrate E univ).h v := by
  change (tame E).h (betti (AffineRings.affine A) v) = _
  rw [different _ E,determines]

def Claims :=
  (∀ (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R],
    ∃ e : (deRham R).H ≃ₗ[ℂ] (singular R).H, ∀ (E : Emb R) (v), (tame E).h (e v) = (integrate E univ).h v) ∧
  (∀ (R S : Type) [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    [Algebra.Smooth ℂ R] [Algebra.Smooth ℂ S] (g : R →ₐ[ℂ] S) (v),
    comparison S ((SmoothDescent.pull g).h v) = (Cochains.global (pre g)).h (comparison R v))
theorem verified : Claims := ⟨fun A _ _ _ => ⟨comparison A,values A⟩,
  fun _ _ _ _ _ _ _ _ g v => commute _ _ g v⟩

end SharpPeriods.AlgebraicBundleCompare
