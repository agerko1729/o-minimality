module

public import PeriodPureSpan.Rows

@[expose] public section

/-! # Transport of form rows under chart isomorphisms -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureSpan
open Cech AlgebraicPairs AlgebraicBundleCech AlgebraicBundleDiagram DeRham


variable {K R L : Type} [CommRing K] [CommRing R] [CommRing L] [Algebra K R] [Algebra K L]

def pullIso (e : R ≃ₐ[K] L) (n : ℕ) : Omega K R n ≃+ Omega K L n :=
  { pull e.toAlgHom n with
    invFun := pull e.symm.toAlgHom n
    left_inv z := by
      change pull _ n (pull _ n z) = _
      rw [←pull_comp,show e.symm.toAlgHom.comp e.toAlgHom = _ from e.symm_comp,pull_id]
    right_inv z := by
      change pull _ n (pull _ n z) = _
      rw [←pull_comp,show e.toAlgHom.comp e.symm.toAlgHom = _ from e.comp_symm,pull_id] }

/-- The only input beyond the intersection rings is an isomorphism
of the two affine coordinates and their overlap, respecting restriction. -/
structure Charts (A : Covering 2 K) (f g : R →ₐ[K] L) where
  w : A.ring west ≃ₐ[K] R
  e : A.ring east ≃ₐ[K] R
  j : A.ring joint ≃ₐ[K] L
  left : j.toAlgHom.comp (u A) = f.comp w.toAlgHom
  right : j.toAlgHom.comp (v A) = g.comp e.toAlgHom
  absolute : Absolute A

namespace Charts
variable {A : Covering 2 K} {f g : R →ₐ[K] L} (B : Charts A f g) (n : ℕ)

theorem uw (x) : pullIso B.j n (pull (u A) n x) = pull f n (pullIso B.w n x) := by
  change pull _ n (pull _ n x) = pull f n (pull _ n x)
  rw [←pull_comp,B.left,pull_comp]

theorem ve (x) : pullIso B.j n (pull (v A) n x) = pull g n (pullIso B.e n x) := by
  change pull _ n (pull _ n x) = pull g n (pull _ n x)
  rw [←pull_comp,B.right,pull_comp]

include B

theorem curve (h : ∀ n,1<n → Subsingleton (Omega K R n) ∧ Subsingleton (Omega K L n)) : Curve A := by
  intro i k hk
  obtain ⟨hr,hl⟩ := h k hk
  rcases indices i with rfl|rfl|rfl|e
  · exact ⟨fun x y => (pullIso B.w k).injective (hr.elim _ _)⟩
  · exact ⟨fun x y => (pullIso B.e k).injective (hr.elim _ _)⟩
  · exact ⟨fun x y => (pullIso B.j k).injective (hl.elim _ _)⟩
  exact empty A B.absolute e k

theorem surj (h : ∀ z,∃ x y,pull g n y - pull f n x = z) : Surj A n := by
  intro z
  obtain ⟨x,y,e⟩ := h (pullIso B.j n z)
  refine ⟨(pullIso B.w n).symm x,(pullIso B.e n).symm y,(pullIso B.j n).injective ?_⟩
  rw [map_sub,B.uw,B.ve,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,e]

theorem inj (h : ∀ x y,pull f n x = pull g n y → x=0 ∧ y=0) : Inj A n := by
  intro x y t
  have e := congrArg (pullIso B.j n) t
  rw [B.uw,B.ve] at e
  obtain ⟨u,v⟩ := h _ _ e
  exact ⟨(pullIso B.w n).injective (u.trans (map_zero _).symm),
    (pullIso B.e n).injective (v.trans (map_zero _).symm)⟩

end Charts
end SharpPeriods.PureSpan
