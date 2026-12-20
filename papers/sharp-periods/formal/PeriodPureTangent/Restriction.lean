module

public import PeriodPureTangent.Forms

@[expose] public section

/-! # Naturality under restriction of affine charts -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureTangent
open PureCharts (SpaceOf Algebraic)
open PureDisk (Atlas)
open PureLogarithm Schemes
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar
variable {x:Point X}

variable (v:affine S ⟶ X)[IsOpenImmersion v.left](f:R→ₐ[ℂ]S)(e:specMap f ≫ u=v)
include e

omit [IsOpenImmersion u.left] [IsOpenImmersion v.left] in
theorem linear (a:Character S):applyAt u (a.comp f)=applyAt v a:=by
  change specMap (a.comp f) ≫ u=specMap a ≫ v
  rw [spec_comp,Category.assoc,e]

omit [IsOpenImmersion u.left] [IsOpenImmersion v.left] in
theorem subset :O v⊆O u:=fun _ ⟨y,k⟩=>⟨y.comp f,(linear u v f e y).trans k⟩

theorem restrict (a:R)(k:x∈O v):get v (f a) x=get u a x:=by
  obtain ⟨y,rfl⟩:=k
  rw [see,←linear u v f e,see];rfl

theorem natural (η:F R)(t:x∈O v):form A h v (DeRham.pull f 1 η) x=form A h u η x:=by
  have d:=subset u v f e t
  obtain ⟨w,rfl⟩:=DeRham.symbol_surj ℂ η
  rw [DeRham.project_sum,map_sum,map_sum,map_sum,Finset.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _=>?_
  rw [DeRham.pull_smul,DeRham.pull_symbol,scalar _ _ _ _ _ t,scalar _ _ _ _ _ d,
    letter _ _ _ _ t,letter _ _ _ _ d,comp_apply,restrict _ _ _ e _ t]
  have l:get v (f (b 0)) ∘ A.chart x=ᶠ[𝓝 (center A x)] get u (b 0) ∘ A.chart x:=
    (window A v t).mono fun _ p=>restrict _ _ _ e _ p.2
  exact congrArg _ l.deriv_eq

end SharpPeriods.PureTangent
