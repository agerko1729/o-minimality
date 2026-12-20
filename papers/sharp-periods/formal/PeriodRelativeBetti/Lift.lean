module

public import PeriodRelativeBetti.Family
public import PeriodBetti.Projection

@[expose] public section

/-!
# Existence and uniqueness of transport in the pulled-back relative pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open scoped Topology Classical
open CategoryTheory Set Filter Cycles.Transport Variation.Paths unitInterval

namespace Family

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)
  {s t : S} (γ : Path s t)

def enter (i : I) {x : S} (hi : γ i = x) : F.hom k x →ₗ[ℂ] H (F.bundle.pull γ) k :=
  ((singular k).map (F.bundle.includeAt γ i hi)).hom.comp (forward k (F.iso x)).toLinearMap

def constant (w : ∀ i, F.hom k (γ i)) : Prop :=
  ∀ i j, F.enter k γ i rfl (w i) = F.enter k γ j rfl (w j)

variable (h : F.Trivializes)

include h

theorem localProducts : Retraction.LocalProducts F.bundle γ := by
  intro i
  obtain ⟨U,P,hU,hP⟩ := h (γ i)
  exact ⟨U,P,hP,γ.continuous.continuousAt hU⟩

theorem faithful (i : I) {x : S} (hi : γ i = x) : Function.Injective (F.enter k γ i hi) :=
  (Retraction.injective F.bundle γ (F.localProducts γ h) i hi (singular k)).comp (forward k (F.iso x)).injective

theorem travels (a : F.hom k s) : ∃! b, F.Travels k γ a b := by
  let E := F.enter k γ 0 γ.source a
  let R (i : I) := ∃ b, E = F.enter k γ i rfl b
  have hh (i : I) (x : S) (hi : γ i = x) : R i ↔ ∃ b, E = F.enter k γ i hi b := by subst x;rfl
  have h0 : R 0 := (hh 0 _ γ.source).mpr ⟨a,rfl⟩
  have h1 : R 1 := by
    apply propagate R _ h0
    intro i
    obtain ⟨U,P,hP,hU⟩ := F.localProducts γ h i
    refine ⟨γ ⁻¹' U,hU,fun j l ⟨δ,hδ⟩ ⟨b,hb⟩ => ?_⟩
    have hj : γ j ∈ U := by simpa using hδ 0
    have hl : γ l ∈ U := by simpa using hδ 1
    let c := F.transport k P hj hl b
    have he := (F.travels_iff k P hP (δ.map γ.continuous) hδ hj hl b c).mpr rfl
    exact ⟨c,hb.trans (identifies F.bundle γ δ he)⟩
  obtain ⟨b,hb⟩ := (hh 1 _ γ.target).mp h1
  exact ⟨b,hb,fun c hc => F.faithful k γ h 1 γ.target (hc.symm.trans hb)⟩

theorem segment {i j : I} (δ : Path i j) (a : F.hom k (γ i)) (b : F.hom k (γ j)) :
    F.Travels k (δ.map γ.continuous) a b ↔ F.enter k γ i rfl a = F.enter k γ j rfl b := by
  refine ⟨identifies F.bundle γ δ,fun he => ?_⟩
  obtain ⟨c,hc,_⟩ := F.travels k (δ.map γ.continuous) h a
  have eq : c = b := F.faithful k γ h j rfl ((identifies F.bundle γ δ hc).symm.trans he)
  exact eq ▸ hc

theorem across (i j : I) {x y : S} (hx : γ i = x) (hy : γ j = y) (a : F.hom k x) :
    ∃! b, F.enter k γ i hx a = F.enter k γ j hy b := by
  subst x
  subst y
  let _ : LocallyPathConnectedSpace I := Convex.locallyPathConnectedSpace ℝ (convex_Icc _ _)
  let _ : PathConnectedSpace I := PathConnectedSpace.of_locallyPathConnectedSpace
  let δ : Path i j := (PathConnectedSpace.joined i j).somePath
  obtain ⟨b,hb,_⟩ := F.travels k (δ.map γ.continuous) h a
  have he := (F.segment k γ h δ a b).mp hb
  exact ⟨b,he,fun c hc => F.faithful k γ h j rfl (hc.symm.trans he)⟩

def lift (a : F.hom k s) (i : I) {x : S} (hx : γ i = x) : F.hom k x :=
  (F.across k γ h 0 i γ.source hx a).choose

theorem enters (a : F.hom k s) (i : I) {x : S} (hx : γ i = x) :
    F.enter k γ i hx (F.lift k γ h a i hx) = F.enter k γ 0 γ.source a :=
  (F.across k γ h 0 i γ.source hx a).choose_spec.1.symm

theorem lift_constant (a : F.hom k s) : F.constant k γ (fun i => F.lift k γ h a i rfl) :=
  fun i j => (F.enters k γ h a i rfl).trans (F.enters k γ h a j rfl).symm

end Family

end SharpPeriods.RelativeBetti
