module

public import PeriodRelativePotential.Intrinsic

@[expose] public section

/-!
# Continuous local potentials on the entire analytification
-/

noncomputable section

namespace SharpPeriods.RelativePotential

open Set Function Filter CategoryTheory AlgebraicGeometry
open AlgebraicBundleSheet AlgebraicBundleLine Schemes
open PureCup PureDisk Cycles.Chains
open scoped Topology Classical AffineRings Schemes
set_option autoImplicit false
variable {X Y : Space} {R J : Type} [CommRing R] [Algebra ℂ R] [Fintype J]
  (D : Sheet ℂ R J) (a : affine R ⟶ X)
open AlgebraicBundle (Op)
open PureCharts (cm)
open DeligneCech (points)
open PureLocal (pull)
variable (f : Raw (points X) 1)


theorem sheet [Smooth X.hom] (q : Analytic f) (x : Point X) :
    ∃ (V : Op X) (y : Character (Op.ring V)) (J : Type) (_ : Fintype J) (D : Sheet ℂ (Op.ring V) J),
      cm (Op.chart V).enter y=x ∧ Primitive D (Op.chart V).enter f y := by
  obtain ⟨O,v,p⟩ := q x
  obtain ⟨V,h,hv,t⟩ := Op.standard O _ v
  have := t
  obtain ⟨J,_,⟨D⟩⟩ := SmoothDescent.standard ℂ (Op.ring V)
  have j : x∈range (Op.chart V).map := (Op.chart V).image.superset ((Chart.support_open_eq _ _).superset h)
  obtain ⟨u,e⟩ := j
  exact ⟨V,u,J,inferInstance,D,e,p V hv J D u⟩

def Potential {Y : TopCat.{0}} (g : Raw Y 1) := ∀ x:Y,∃ p:Y → ℂ,ContinuousAt p x ∧ ∃ U∈𝓝 x,Pulls g p U

theorem project {Y Z : TopCat.{0}} (g : Raw Y 1) (b : C(Z,Y)) (e : Topology.IsOpenEmbedding b)
    (p : Z → ℂ) {x : Z} (v : ContinuousAt p x) {U : Set Z} (u : U∈𝓝 x) (h : Pulls (pull b g) p U) :
    ∃ t:Y → ℂ,ContinuousAt t (b x) ∧ ∃ A∈𝓝 (b x),Pulls g t A := by
  let t := Function.extend b p (fun _ => 0)
  have q (y : Z) : t (b y)=p y := e.injective.extend_apply _ _ _
  refine ⟨t,e.continuousAt_iff.mp ?_,b '' U,e.isOpenMap.image_mem_nhds u,fun σ hσ => ?_⟩
  · rw [show t ∘ b=p from funext q];exact v
  obtain ⟨τ,d,rfl⟩ := PureLocal.lift_edge e.isEmbedding hσ
  change pull b g τ=t (b (atV τ 1))-t (b (atV τ 0))
  rw [q,q];exact h τ d

theorem potential [Smooth X.hom] (q : Analytic f) : Potential f := by
  intro x
  obtain ⟨O,y,K,_,D,rfl,k,A,U,v,p⟩ := sheet f q x
  exact project f (cm (Op.chart O).enter) (chart_embedding _) (k ∘ coords D)
    (A.continuousAt.comp (local_homeo D).continuous.continuousAt) v p


end SharpPeriods.RelativePotential
