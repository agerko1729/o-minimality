module

public import PeriodSchemes.Ground
public import PeriodCycles.Path

@[expose] public section

/-!
# Relative Betti classes of a pullback of continuous families
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Cycles.Transport

variable {S T X Y : Type} [TopologicalSpace S] [TopologicalSpace T]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- A pullback of continuous families of relative pairs.
The inverse is continuous jointly in the base and the point. -/
structure BaseChange (B : Bundle S X) (D : Bundle T Y) (θ : S → T) where
  base : Continuous θ
  proj : C(X,Y)
  maps : ∀ s, MapsTo proj (B.locus s) (D.locus (θ s))
  relative : ∀ s x, x ∈ B.locus s → (x ∈ B.boundary s ↔ proj x ∈ D.boundary (θ s))
  lift : C({z : S × Y // z.2 ∈ D.locus (θ z.1)},X)
  into : ∀ z, lift z ∈ B.locus z.val.1
  after : ∀ z, proj (lift z) = z.val.2
  unique : ∀ s, InjOn proj (B.locus s)

namespace BaseChange

variable {B : Bundle S X} {D : Bundle T Y} {θ : S → T} (L : BaseChange B D θ)

def point (s : S) : B.space s ≃ₜ D.space (θ s) where
  toFun x := ⟨L.proj x.val,L.maps s x.2⟩
  invFun x := ⟨L.lift ⟨(s,x.val),x.2⟩, L.into ⟨(s,x.val),x.2⟩⟩
  left_inv x := Subtype.ext (L.unique _ (L.into ⟨(s,L.proj x.val),L.maps s x.2⟩) x.2 (L.after ⟨(s,L.proj x.val),L.maps s x.2⟩))
  right_inv x := Subtype.ext (L.after ⟨(s,x.val),x.2⟩)
  continuous_toFun := (L.proj.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (L.lift.continuous.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)).subtype_mk _

def iso (s : S) : B.fiber s ≅ D.fiber (θ s) :=
  ofHomeomorph (L.point s) (fun x => L.relative _ _ x.2)

def betti (k : ℕ) (s : S) : (singular k).obj (B.fiber s) ≅ (singular k).obj (D.fiber (θ s)) :=
  (singular k).mapIso (L.iso s)

def equiv (k : ℕ) (s : S) : (singular k).obj (B.fiber s) ≃ (singular k).obj (D.fiber (θ s)) :=
  ((forget (ModuleCat ℂ)).mapIso (L.betti k s)).toEquiv

end BaseChange
end SharpPeriods.Schemes
