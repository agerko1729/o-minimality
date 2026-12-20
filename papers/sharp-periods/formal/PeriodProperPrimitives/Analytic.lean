module

public import PeriodProperPrimitives.Extension

@[expose] public section

/-!
# Analytic primitives along holomorphic probes and algebraic maps
-/

noncomputable section

namespace SharpPeriods.ProperPrimitives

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
open RelativeBetti.DiscMonodromy (Germ)
open AlgebraicBundle (Probe FieldPoint)
open CurveTest.DiscGerm (O K)
open BoundaryCrossings (incl)
open scoped CurveTest CurveTest.DiscGerm
variable [Smooth X.hom] [Smooth Y.hom]


open RelativeBetti.DiscMonodromy (enter)
open Hodge (Vec)
open HodgeComparison (Curve)
variable {n : ℕ} {v : Hodge.Vec n → Point Y} {z : Hodge.Vec n}

omit [Smooth X.hom] [Smooth Y.hom] in
theorem probes (b : Y ⟶ X) (h : Probe v z) : Probe (along b ∘ v) z := by
  refine ⟨(continuous_along b).continuousAt.comp h.continuous,fun V t a => ?_⟩
  have u : origin (v z)∈b.left ⁻¹ᵁ V.val := by
    change b.left (origin (v z))∈V.val
    rwa [←origin_along]
  obtain ⟨U,w,s⟩ := Op.neighborhood _ _ u
  obtain ⟨φ,hφ⟩ := RelativeBetti.DiscMonodromy.square b V U s
  refine (h.analytic U w (φ a)).congr ?_
  filter_upwards [h.continuous.eventually ((Op.open_locus U).mem_nhds w)] with y hy
  obtain ⟨q,k⟩ := (Op.range_point U).superset hy
  have r : along b (Op.point U q)=Op.point V (q.comp φ) := by
    change (specMap q ≫ enter U) ≫ b=specMap _ ≫ enter V
    rw [spec_comp,Category.assoc,Category.assoc,hφ]
  simp only [comp_apply,←k,r,Op.value_eq _ _ (Op.mem _ _),Op.char_point,AlgHom.comp_apply]

def At (p : Point X → ℂ) (x : Point X) :=
  ∀ {n : ℕ} (v : Hodge.Vec n → Point X) (z : Hodge.Vec n),Probe v z → v z=x → AnalyticAt ℂ (p ∘ v) z

omit [Smooth X.hom] in
theorem At.curve {p : Point X → ℂ} {v : ℂ → Point X} {z : ℂ} (h : At p (v z)) (k : Curve v z) :
    AnalyticAt ℂ (p ∘ v) z :=
  (h _ _ k rfl).comp (x:=z) (f:=fun a : ℂ => fun _ : Fin 1 => a) (analyticAt_pi_iff.mpr fun _ => analyticAt_id)

theorem primitive (h : RelativePotential.Analytic f) (x : Point X) :
    ∃ p,At p x ∧ ∃ U∈𝓝 x,Pulls f p U := by
  obtain ⟨V,y,I,_,D,rfl,k,hk,U,hU,q⟩ := RelativePotential.sheet f h x
  let b := cm (Op.chart V).enter
  let m : Point X → I → ℂ := fun t i => Op.value V (D.frame.x i) t
  have e (s : Op.ring V →ₐ[ℂ] ℂ) : m (b s)=AlgebraicBundleSheet.coords D s := by
    funext i
    change Op.value V _ (Op.point V s)=_
    rw [Op.value_eq _ _ (Op.mem _ _),Op.char_point]
    rfl
  refine ⟨k ∘ m,?_,b '' U,(Op.embedding V).isOpenMap.image_mem_nhds hU,?_⟩
  · intro l v z hv g
    have a : AnalyticAt ℂ (m ∘ v) z := analyticAt_pi_iff.mpr fun i => hv.analytic V (g.symm ▸ Op.mem V y) _
    have c : (m ∘ v) z=AlgebraicBundleSheet.coords D y := (congrArg m g).trans (e y)
    exact (c.symm ▸ hk).comp a
  intro σ hσ
  obtain ⟨τ,d,rfl⟩ := PureLocal.lift_edge (p:=b) (Op.embedding V).isEmbedding hσ
  change pull b f τ=k (m (b (atV τ 1)))-k (m (b (atV τ 0)))
  exact (q τ d).trans (congrArg₂ (fun s t => k s-k t) (e _).symm (e _).symm)

end SharpPeriods.ProperPrimitives
