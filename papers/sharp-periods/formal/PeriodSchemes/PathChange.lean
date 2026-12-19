module

public import PeriodSchemes.BaseChange

@[expose] public section

/-!
# Endpoint comparison over the whole path pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Cycles.Transport unitInterval

namespace BaseChange

variable {S T X Y : Type} [TopologicalSpace S] [TopologicalSpace T]
  [TopologicalSpace X] [TopologicalSpace Y] {B : Bundle S X} {D : Bundle T Y} {θ : S → T}
  (L : BaseChange B D θ) {s t : S} (γ : Path s t)

def along : B.along γ ≃ₜ D.along (γ.map L.base) where
  toFun x := ⟨(x.val.1,L.proj x.val.2), L.maps _ x.2⟩
  invFun x := ⟨(x.val.1,L.lift ⟨(γ x.val.1,x.val.2),x.2⟩), L.into ⟨(γ x.val.1,x.val.2),x.2⟩⟩
  left_inv x := Subtype.ext (Prod.ext rfl (L.unique _ (L.into ⟨(γ x.val.1,L.proj x.val.2),L.maps (γ x.val.1) x.2⟩) x.2 (L.after ⟨(γ x.val.1,L.proj x.val.2),L.maps (γ x.val.1) x.2⟩)))
  right_inv x := Subtype.ext (Prod.ext rfl (L.after ⟨(γ x.val.1,x.val.2),x.2⟩))
  continuous_toFun := ((continuous_fst.prodMk (L.proj.continuous.comp continuous_snd)).comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have hu : Continuous (fun x : D.along (γ.map L.base) => x.val.1) := continuous_fst.comp continuous_subtype_val
    have hv : Continuous (fun x : D.along (γ.map L.base) => x.val.2) := continuous_snd.comp continuous_subtype_val
    exact (hu.prodMk (L.lift.continuous.comp (((γ.continuous.comp hu).prodMk hv).subtype_mk _))).subtype_mk _

def pathIso : B.pull γ ≅ D.pull (γ.map L.base) :=
  ofHomeomorph (L.along γ) (fun x => L.relative _ _ x.2)

theorem endpoint (i : I) {w : S} (he : γ i = w) :
    B.includeAt γ i he ≫ (L.pathIso γ).hom =
      (L.iso w).hom ≫ D.includeAt (γ.map L.base) i (congrArg θ he) := by
  apply pair_ext
  ext x
  rfl

/-- Equality of the endpoint classes in the path pair is
unchanged after base change. -/
theorem travels (k : ℕ) (c : (singular k).obj (B.fiber s)) (d : (singular k).obj (B.fiber t)) :
    B.Travels γ (singular k) c d ↔
      D.Travels (γ.map L.base) (singular k) (L.equiv k s c) (L.equiv k t d) := by
  let H := singular k
  let e := ((forget (ModuleCat ℂ)).mapIso (H.mapIso (L.pathIso γ))).toEquiv
  have hh (i : I) (w : S) (he : γ i = w) (v : H.obj (B.fiber w)) :
      e (H.map (B.includeAt γ i he) v) = H.map (D.includeAt (γ.map L.base) i (congrArg θ he)) (L.equiv k w v) := by
    change (H.map (B.includeAt γ i he) ≫ H.map (L.pathIso γ).hom) v =
      (H.map (L.iso w).hom ≫ H.map (D.includeAt (γ.map L.base) i (congrArg θ he))) v
    rw [← Functor.map_comp,← Functor.map_comp,L.endpoint]
  exact e.injective.eq_iff.symm.trans (congrArg₂ Eq (hh 0 s γ.source c) (hh 1 t γ.target d)).to_iff

end BaseChange
end SharpPeriods.Schemes
