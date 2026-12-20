module

public import PeriodAlgebraicBundleDescent.Binary
public import PeriodAlgebraicBundleDescent.Mayer

@[expose] public section

/-! # Gauss–Manin action on relative affine cohomology -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleDescent

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative
variable {K A B C D : Type} [CommRing K] [Algebra ℂ K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
  [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C] [Algebra ℂ D]
  [IsScalarTower ℂ K A] [IsScalarTower ℂ K B] [IsScalarTower ℂ K C] [IsScalarTower ℂ K D]
  {f : A →ₐ[K] B} {g : A →ₐ[K] C} {u : B →ₐ[K] D} {v : C →ₐ[K] D} {x y : A}

theorem comp (f : A →ₐ[K] B) (g : B →ₐ[K] C) (z) : (morph (g.comp f)).f z = (morph g).f ((morph f).f z) :=
  funext fun n => DeRham.pull_comp f n g (z n)
theorem identity (z) : (morph (AlgHom.id K A)).f z = z := funext fun n => DeRham.pull_id n (z n)

theorem equivalent (e : A ≃ₐ[K] B) : Bijective (morph e.toAlgHom).f := by
  refine ⟨LeftInverse.injective (g := (morph e.symm.toAlgHom).f) ?_,
    RightInverse.surjective (g := (morph e.symm.toAlgHom).f) ?_⟩
  · intro z; rw [← comp,show e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K A by ext; simp,identity]
  · intro z; rw [← comp,show e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id K B by ext; simp,identity]

variable (H : Square f g u v x y)
include H in
theorem Square.absolute : Map.Commutes (morph (abs f)) (morph (abs v)) (morph (abs g)) (morph (abs u)) := by
  intro z
  rw [← comp,← comp,show (abs u).comp (abs f) = (abs v).comp (abs g) from AlgHom.ext H.eval]

variable {n : ℕ} (T : Coframe.Coordinates ℂ K (Fin n))
include H in
theorem Square.regular (a : Submersive A T) (b : Submersive B T) (c : Submersive C T) (d : Submersive D T)
    (hb : (family B T b).Regular) (hc : (family C T c).Regular) (hd : (family D T d).Regular) : (family A T a).Regular :=
  gluing (compatible T u b d) (compatible T v c d) (compatible T f a b) (compatible T g a c)
    H.absolute H.square H.mayer.1 hb hc hd

end SharpPeriods.AlgebraicBundleDescent


end

/-! ## Unrestricted smooth affine families -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleDescent

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative Subcover
variable {K R : Type} [CommRing K] [Algebra ℂ K] [CommRing R]
  [Algebra ℂ R] [Algebra K R] [IsScalarTower ℂ K R]
  {n : ℕ} (T : Coframe.Coordinates ℂ K (Fin n))

theorem sub [Algebra.Smooth K R] (a : R) : Submersive (Loc a) T := by
  have : Algebra.FormallySmooth K (Loc a) := Algebra.FormallySmooth.comp K R _
  exact smooth_submersive K _ T

theorem local_regular [Algebra.Smooth ℂ K] [Algebra.Smooth K R] (a : R) :
    (family (Loc a) T (sub T a)).Regular := by
  refine AlgebraicBundleRelative.principal T (fun b => (family (Loc b) T (sub T b)).Regular) ?_ ?_ a
  · exact fun b h => h.regular (sub T b)
  intro x y b e h k l
  exact (principal K b x y e).regular T (sub T b) (sub T _) (sub T _) (sub T _) h k l

theorem regular [Algebra.Smooth ℂ K] [Algebra.Smooth K R] (h : Submersive R T) :
    (family R T h).Regular := by
  let e := (IsLocalization.atOne R (Loc (1:R))).restrictScalars K
  exact embedding (compatible T e.toAlgHom h (sub T 1)).relates.linear
    ((morph e.toAlgHom).bijective (equivalent e)).1 (local_regular T (1:R))

def Claims := ∀ (K R : Type) [CommRing K] [Algebra ℂ K] [CommRing R]
    [Algebra ℂ R] [Algebra K R] [IsScalarTower ℂ K R] [Algebra.Smooth ℂ K] [Algebra.Smooth K R]
    (n : ℕ) (T : Coframe.Coordinates ℂ K (Fin n)),
  let F := family R T (smooth_submersive K R T)
  F.Regular ∧ (∀ [IsDomain K], Nonempty F.Frame)

theorem verified : Claims := by
  intro K R _ _ _ _ _ _ _ _ n T
  have h := regular T (smooth_submersive K R T)
  exact ⟨h,Family.framed _ h⟩

end SharpPeriods.AlgebraicBundleDescent
