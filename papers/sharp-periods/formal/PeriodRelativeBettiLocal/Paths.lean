module

public import PeriodRelativeBettiLocal.Stable

@[expose] public section

/-!
# Unique transport along all paths from integral invariance
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Local

open scoped BigOperators

open scoped Topology Classical
open CategoryTheory Set Filter Cycles.Transport unitInterval

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)
  {s t : S} (γ : Path s t)

theorem path_iso (h : Invariant F) (i : I) {x : S} (hi : γ i = x) :
    Function.Bijective (F.enter k γ i hi) := by
  subst x
  have hz := complex_iso k _ (h.paths γ i k)
  exact ((ConcreteCategory.isIso_iff_bijective _).mp hz).comp (forward k (F.iso _)).bijective

variable (h : Stable F)

include h

theorem faithful (i : I) {x : S} (hi : γ i = x) : Function.Injective (F.enter k γ i hi) :=
  h.elim (fun ha => F.faithful k γ ha i hi) (fun ha => (path_iso F k γ ha i hi).1)

theorem across (i j : I) {x y : S} (hx : γ i = x) (hy : γ j = y) (a : F.hom k x) :
    ∃! b, F.enter k γ i hx a = F.enter k γ j hy b := by
  rcases h with h | h
  · exact F.across k γ h i j hx hy a
  have h' := path_iso F k γ h j hy
  obtain ⟨b,hb⟩ := h'.2 (F.enter k γ i hx a)
  exact ⟨b,hb.symm,fun c hc => h'.1 (hc.symm.trans hb.symm)⟩

theorem travels (a : F.hom k s) : ∃! b, F.Travels k γ a b :=
  across F k γ h 0 1 γ.source γ.target a

theorem returns (b : F.hom k t) : ∃ a, F.Travels k γ a b := by
  obtain ⟨a,ha,_⟩ := across F k γ h 1 0 γ.target γ.source b
  exact ⟨a,ha.symm⟩

theorem segment {i j : I} (δ : Path i j) (a : F.hom k (γ i)) (b : F.hom k (γ j)) :
    F.Travels k (δ.map γ.continuous) a b ↔ F.enter k γ i rfl a = F.enter k γ j rfl b := by
  refine ⟨Variation.Paths.identifies F.bundle γ δ,fun he => ?_⟩
  obtain ⟨c,hc,_⟩ := travels F k (δ.map γ.continuous) h a
  have eq : c = b := faithful F k γ h j rfl ((Variation.Paths.identifies F.bundle γ δ hc).symm.trans he)
  exact eq ▸ hc

def lift (a : F.hom k s) (i : I) {x : S} (hx : γ i = x) : F.hom k x :=
  (across F k γ h 0 i γ.source hx a).choose

theorem enters (a : F.hom k s) (i : I) {x : S} (hx : γ i = x) :
    F.enter k γ i hx (lift F k γ h a i hx) = F.enter k γ 0 γ.source a :=
  (across F k γ h 0 i γ.source hx a).choose_spec.1.symm

theorem lift_constant (a : F.hom k s) : F.constant k γ (fun i => lift F k γ h a i rfl) :=
  fun i j => (enters F k γ h a i rfl).trans (enters F k γ h a j rfl).symm

end SharpPeriods.RelativeBetti.Local
