module

public import PeriodRelativeBetti.System
public import PeriodRelativeBetti.Lift

@[expose] public section

/-!
# Dual parallelism is equality of relative homology classes in the path pullback
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open scoped Topology Classical
open CategoryTheory Set Filter Cycles.Transport unitInterval

namespace Family

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)
  {s t : S} (γ : Path s t) (w : ∀ i, F.hom k (γ i))

/-- Every flat local section pairs locally constantly with the moving class. -/
def Carries : Prop :=
  ∀ i u, u ∈ F.germs k (γ i) → ∀ᶠ j in 𝓝 i, u (γ j) (w j) = u (γ i) (w i)

private theorem tests (h : F.Carries k γ w) {U : Set S} (P : Product F.bundle U)
    {i j : I} (δ : Path i j) (hδ : ∀ l, γ (δ l) ∈ interior U) (v : Cohomology P.model k) :
    F.spread k P v (γ i) (w i) = F.spread k P v (γ j) (w j) := by
  let g (l : I) := F.spread k P v (γ l) (w l)
  have he : IsLocallyConstant (g ∘ δ) := (IsLocallyConstant.iff_eventually_eq _).mpr fun l =>
    δ.continuous.continuousAt.eventually (h (δ l) _ (F.spread_germ k P (mem_interior_iff_mem_nhds.mp (hδ l)) v))
  have hh := he.apply_eq_of_preconnectedSpace 0 1
  simpa only [Function.comp_apply, Path.source, Path.target] using hh

/-- No finiteness condition is needed in either direction.
Individual dual tests propagate separately along each small path. -/
theorem carries_iff (hb : F.Trivializes) : F.Carries k γ w ↔ F.constant k γ w := by
  let _ : LocallyPathConnectedSpace I := Convex.locallyPathConnectedSpace ℝ (convex_Icc _ _)
  constructor
  · intro h
    let g (i : I) := F.enter k γ i rfl (w i)
    have he : IsLocallyConstant g := by
      refine (IsLocallyConstant.iff_eventually_eq _).mpr fun i => ?_
      obtain ⟨U,P,hU,hP⟩ := hb (γ i)
      have hh : γ ⁻¹' interior U ∈ 𝓝 i := γ.continuous.continuousAt (interior_mem_nhds.mpr hU)
      filter_upwards [joins I i _ hh] with j hj
      obtain ⟨δ,hδ⟩ := hj
      have hv (l : I) : γ (δ l) ∈ U := interior_subset (hδ l)
      have hs : γ i ∈ U := by simpa using hv 0
      have ht : γ j ∈ U := by simpa using hv 1
      symm
      apply (F.segment k γ hb δ _ _).mp
      apply (F.travels_iff k P hP _ hv hs ht _ _).mpr
      apply (forward k (F.chart P ht)).symm.injective
      rw [transport,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
      apply Module.eval_apply_injective ℂ
      refine LinearMap.ext fun v => ?_
      have hz := F.tests k γ w h P δ hδ v
      rw [F.spread_at k P hs,F.spread_at k P ht] at hz
      exact hz
    exact he.apply_eq_of_preconnectedSpace
  · intro h i u hu
    obtain ⟨W,hW,hw⟩ := hu
    have hh : γ ⁻¹' W ∈ 𝓝 i := γ.continuous.continuousAt hW
    filter_upwards [joins I i _ hh] with j hj
    obtain ⟨δ,hδ⟩ := hj
    exact (hw (δ.map γ.continuous) hδ _ _ ((F.segment k γ hb δ _ _).mpr (h i j))).symm

/-- Endpoint evaluations use equality of base points only. -/
def atTime (i : I) {x : S} (hx : γ i = x) : F.hom k x := hx ▸ w i

theorem enters_atTime (i : I) {x : S} (hx : γ i = x) :
    F.enter k γ i hx (F.atTime k γ w i hx) = F.enter k γ i rfl (w i) := by
  subst x
  rfl

theorem endpoint (hb : F.Trivializes) (a : F.hom k s) (b : F.hom k t) :
    F.Travels k γ a b ↔ ∃! z : ∀ i, F.hom k (γ i), F.Carries k γ z ∧
      F.atTime k γ z 0 γ.source = a ∧ F.atTime k γ z 1 γ.target = b := by
  constructor
  · intro h
    let v := fun i => F.lift k γ hb a i rfl
    refine ⟨v,⟨(F.carries_iff k γ v hb).mpr (F.lift_constant k γ hb a),?_,?_⟩,?_⟩
    · apply F.faithful k γ hb 0 γ.source
      rw [F.enters_atTime]
      exact F.enters k γ hb a 0 rfl
    · apply F.faithful k γ hb 1 γ.target
      rw [F.enters_atTime]
      exact (F.enters k γ hb a 1 rfl).trans h
    · rintro z ⟨hz,ha,_⟩
      funext i
      apply F.faithful k γ hb i rfl
      rw [show F.enter k γ i rfl (v i) = _ from F.enters k γ hb a i rfl,← ha,F.enters_atTime]
      exact (F.carries_iff k γ z hb).mp hz i 0
  · rintro ⟨z,⟨hz,rfl,rfl⟩,_⟩
    change F.enter k γ 0 γ.source _ = F.enter k γ 1 γ.target _
    rw [F.enters_atTime,F.enters_atTime]
    exact (F.carries_iff k γ z hb).mp hz 0 1

end Family

end SharpPeriods.RelativeBetti
