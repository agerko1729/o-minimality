module

public import PeriodMixedGlobal
public import PeriodRationalHodge.Map

@[expose] public section

/-!
# Homology transport and its inverse dual on an arbitrary stable pair
-/

noncomputable section

open Set Filter Function Module
open scoped Classical Topology

namespace SharpPeriods.RationalHodge

open RelativeBetti unitInterval
variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)
  (h : Local.Stable F) {s t : S} (γ : Path s t) (i : I) {x : S} (hx : γ i = x)

def lift : F.hom k s →ₗ[ℂ] F.hom k x where
  toFun a := Local.lift F k γ h a i hx
  map_add' a b := by
    apply Local.faithful F k γ h i hx
    simp only [map_add,Local.enters]
  map_smul' c a := by
    apply Local.faithful F k γ h i hx
    simp only [map_smul,Local.enters,RingHom.id_apply]

theorem enters (a : F.hom k s) :
    F.enter k γ i hx (lift F k h γ i hx a) = F.enter k γ 0 γ.source a :=
  Local.enters F k γ h a i hx

theorem bijective : Bijective (lift F k h γ i hx) := by
  constructor
  · intro a b he
    apply Local.faithful F k γ h 0 γ.source
    rw [← enters F k h γ i hx a,← enters F k h γ i hx b,he]
  intro b
  obtain ⟨a,ha,_⟩ := Local.across F k γ h i 0 hx γ.source b
  exact ⟨a,Local.faithful F k γ h i hx ((enters F k h γ i hx a).trans ha.symm)⟩

def chain : F.hom k s ≃ₗ[ℂ] F.hom k x := LinearEquiv.ofBijective _ (bijective F k h γ i hx)

def along : F.V k s ≃ₗ[ℂ] F.V k x := (chain F k h γ i hx).symm.dualMap

theorem evaluate (a : F.hom k s) (v : F.V k s) :
    along F k h γ i hx v (chain F k h γ i hx a) = v a :=
  congrArg v ((chain F k h γ i hx).symm_apply_apply a)

theorem original (v : F.V k s) : along F k h γ 0 γ.source v = v := by
  refine LinearMap.ext fun a => ?_
  have he : chain F k h γ 0 γ.source a = a :=
    Local.faithful F k γ h 0 γ.source (enters F k h γ 0 γ.source a)
  simpa only [he] using evaluate F k h γ 0 γ.source a v

end SharpPeriods.RationalHodge
