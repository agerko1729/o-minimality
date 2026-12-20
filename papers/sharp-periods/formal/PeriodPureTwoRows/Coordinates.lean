module

public import PeriodPureTwoRows.Model

@[expose] public section

/-! # Complex-linear transport of chart coordinates -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureTwoRows
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration
open PureGraded PureSpan AlgebraicPairs DeRham
attribute [local instance] stepsAdd stepsModule AlgebraicBundleRelative.scalar
attribute [local instance] rowGroup rowModule kernelAdd kernelModule
attribute [local instance] overlapAdd overlapModule pairAdd pairModule lowAdd lowModule
variable {K R L : Type} [CommRing K] [Algebra ℂ K] [CommRing R] [CommRing L]
   [Algebra K R] [Algebra K L] [Algebra ℂ R] [Algebra ℂ L]
   [IsScalarTower ℂ K R] [IsScalarTower ℂ K L]

def pullLinear (e : R ≃ₐ[K] L) (n : ℕ) : Omega K R n ≃ₗ[ℂ] Omega K L n where
  __ := pullIso e n
  map_smul' c x := by
    change pull e.toAlgHom n (c • x) = c • pull e.toAlgHom n x
    rw [← IsScalarTower.algebraMap_smul R c x,pull_smul,
      IsScalarTower.algebraMap_apply ℂ K R,AlgHom.commutes,←IsScalarTower.algebraMap_apply ℂ K L,
      IsScalarTower.algebraMap_smul]

variable {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module ℂ U] [Module ℂ V]

/-- A presentation of the form row in two affine coordinates. -/
structure Coordinates (f g : R →ₐ[K] L) (n : ℕ) (t : U →ₗ[ℂ] V) where
  w : (Omega K R n × Omega K R n) ≃ₗ[ℂ] U
  j : Omega K L n ≃ₗ[ℂ] V
  eq : ∀ x y,j (pull g n y-pull f n x) = t (w (x,y))

variable {A : Covering 2 K} [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
  {f g : R →ₐ[K] L} {n : ℕ} {t : U →ₗ[ℂ] V}

def Coordinates.model (E : Coordinates f g n t) (B : Charts A f g) : Model A n t where
  absolute := B.absolute
  charts := ((pullLinear B.w n).prodCongr (pullLinear B.e n)).trans E.w
  overlap := (pullLinear B.j n).trans E.j
  natural z := by
    change E.j (pullIso B.j n (pull (v A) n z.2 - pull (u A) n z.1)) =
      t (E.w (pullIso B.w n z.1,pullIso B.e n z.2))
    rw [map_sub,B.ve,B.uw,E.eq]

end SharpPeriods.PureTwoRows
