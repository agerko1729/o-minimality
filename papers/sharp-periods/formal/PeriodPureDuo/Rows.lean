module

public import PeriodPureDiamond

@[expose] public section

/-! # Cohomology computations with distinct left and right chart rings -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureDuo
open PureGraded PureSpan PureTwoRows AlgebraicPairs DeRham
attribute [local instance] stepsAdd stepsModule AlgebraicBundleRelative.scalar
attribute [local instance] rowGroup rowModule kernelAdd kernelModule
attribute [local instance] overlapAdd overlapModule pairAdd pairModule lowAdd lowModule
variable {K R S L : Type} [CommRing K] [CommRing R] [CommRing S] [CommRing L]
   [Algebra K R] [Algebra K S] [Algebra K L]

structure Charts (A : Covering 2 K) (f : R →ₐ[K] L) (g : S →ₐ[K] L) where
  w : A.ring west ≃ₐ[K] R
  e : A.ring east ≃ₐ[K] S
  j : A.ring joint ≃ₐ[K] L
  left : j.toAlgHom.comp (u A) = f.comp w.toAlgHom
  right : j.toAlgHom.comp (v A) = g.comp e.toAlgHom
  absolute : Absolute A

namespace Charts
variable {A : Covering 2 K} {f : R →ₐ[K] L} {g : S →ₐ[K] L} (B : Charts A f g) (n : ℕ)

theorem uw (x) : pullIso B.j n (pull (u A) n x) = pull f n (pullIso B.w n x) := by
  change pull _ n (pull _ n x) = pull f n (pull _ n x)
  rw [←pull_comp,B.left,pull_comp]

theorem ve (x) : pullIso B.j n (pull (v A) n x) = pull g n (pullIso B.e n x) := by
  change pull _ n (pull _ n x) = pull g n (pull _ n x)
  rw [←pull_comp,B.right,pull_comp]

include B in
theorem curve (h : ∀ n,1<n → Subsingleton (Omega K R n) ∧ Subsingleton (Omega K S n) ∧
    Subsingleton (Omega K L n)) : Curve A := by
  intro i k hk
  obtain ⟨hr,hs,hl⟩ := h k hk
  rcases indices i with rfl|rfl|rfl|e
  · exact ⟨fun x y => (pullIso B.w k).injective (hr.elim _ _)⟩
  · exact ⟨fun x y => (pullIso B.e k).injective (hs.elim _ _)⟩
  · exact ⟨fun x y => (pullIso B.j k).injective (hl.elim _ _)⟩
  exact PureSpan.empty A B.absolute e k

end Charts

variable [Algebra ℂ K] [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ L]
   [IsScalarTower ℂ K R] [IsScalarTower ℂ K S] [IsScalarTower ℂ K L]
   {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module ℂ U] [Module ℂ V]

structure Coordinates (f : R →ₐ[K] L) (g : S →ₐ[K] L) (n : ℕ) (t : U →ₗ[ℂ] V) where
  w : (Omega K R n × Omega K S n) ≃ₗ[ℂ] U
  j : Omega K L n ≃ₗ[ℂ] V
  eq : ∀ x y,j (pull g n y-pull f n x) = t (w (x,y))

variable {A : Covering 2 K} [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
  {f : R →ₐ[K] L} {g : S →ₐ[K] L} {n : ℕ} {t : U →ₗ[ℂ] V}

def Coordinates.model (E : Coordinates f g n t) (B : Charts A f g) : Model A n t where
  absolute := B.absolute
  charts := ((pullLinear B.w n).prodCongr (pullLinear B.e n)).trans E.w
  overlap := (pullLinear B.j n).trans E.j
  natural z := by
    change E.j (pullIso B.j n (pull (v A) n z.2 - pull (u A) n z.1)) =
      t (E.w (pullIso B.w n z.1,pullIso B.e n z.2))
    rw [map_sub,B.ve,B.uw,E.eq]

end SharpPeriods.PureDuo
