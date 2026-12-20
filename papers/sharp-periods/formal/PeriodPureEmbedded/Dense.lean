module

public import PeriodPureEmbedded.Closed

@[expose] public section

/-! # Schematic density of the nonempty affine charts of an integral Proj -/

noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureEmbedded
open Schemes

open Koszul SmoothProj PureProj
variable {I R S:Type} [LinearOrder I] [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    {𝒜:ℕ→Submodule ℂ R} [GradedRing 𝒜] {ℬ:ℕ→Submodule ℂ S} [GradedRing ℬ]
    {p:I→R} {q:I→S} (g:SmoothProj.Pair.Map ℂ p q)
    (h:Proj.Standard ℂ p 𝒜) (k:Proj.Standard ℂ q ℬ) (U:Face I)

variable [IsDomain R] (a:∀i,p i∈𝒜 1) (b:Surjective (PureNormalization.eval p))

def opens:Scheme.OpenCover (AlgebraicGeometry.Proj 𝒜) where
  I₀:={i:I // p i≠0}
  X i:=Spec (.of (patch p (basic i.val)))
  f i:=chartMap 𝒜 p h (basic i.val)
  mem₀:=by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x=>?_,fun _=>inferInstance⟩
    have v:x∈⨆i,AlgebraicGeometry.Proj.basicOpen 𝒜 (p i):=by rw [SmoothProj.original_cover p 𝒜 a b];trivial
    obtain ⟨i,hi⟩:=TopologicalSpace.Opens.mem_iSup.mp v
    have t:p i≠0:=by
      intro e;rw [AlgebraicGeometry.Proj.mem_basicOpen,e] at hi
      exact hi x.asHomogeneousIdeal.toIdeal.zero_mem
    refine ⟨⟨i,t⟩,?_⟩
    change x∈(enter 𝒜 p h (basic i)).left.opensRange
    rw [PureProj.image,prod_basic];exact hi

omit [LinearOrder I] in
theorem side {i:I}(t:p i≠0):AlgebraicGeometry.IsIntegral (Spec (.of (patch p (basic i)))):=by
  have:= (PureProjection.ambient (p:=p) (S:=basic i) (by intro k u;rw [Finset.mem_singleton.mp u];exact t)).1
  infer_instance

include h a b in
theorem reduced : AlgebraicGeometry.IsReduced (AlgebraicGeometry.Proj 𝒜):=by
  have v:∀i,AlgebraicGeometry.IsReduced ((opens h a b).X i):=by
    intro i
    have:= side i.prop
    exact inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of (patch p (basic i.val)))))
  exact AlgebraicGeometry.IsReduced.of_openCover _ (opens h a b)

theorem meets {i j:I} (s:p i≠0) (t:p j≠0):
    (range (chartMap 𝒜 p h (basic i))∩range (chartMap 𝒜 p h (basic j))).Nonempty:=by
  have u:(∀k∈(join i j).val,p k≠0):=by
    intro k hk;rcases PureProjection.cases i j _ hk with rfl|rfl <;>assumption
  have:=(PureProjection.ambient u).1
  let z:Spec (.of (patch p (join i j))):=Classical.arbitrary _
  have a:=congrArg (fun f:affine _ ⟶ space 𝒜=>f.left z) (PureProj.restriction 𝒜 p h _ (left i j))
  have b:=congrArg (fun f:affine _ ⟶ space 𝒜=>f.left z) (PureProj.restriction 𝒜 p h _ (right i j))
  exact ⟨_,⟨_,a⟩,⟨_,b⟩⟩

include a b in
theorem dense {i:I} (s:p i≠0):IsSchemeTheoreticallyDominant (chartMap 𝒜 p h (basic i)):=by
  have:=reduced h a b
  let f:=chartMap 𝒜 p h (basic i)
  have:IsDominant f:=⟨dense_iff_inter_open.mpr (by
    rintro U hU ⟨x,hx⟩
    obtain ⟨j,y,rfl⟩:=(opens h a b).exists_eq x
    let g:=chartMap 𝒜 p h (basic j.val)
    have:=side j.prop
    obtain ⟨z,hz,v,rfl⟩:=meets h s j.prop
    have e:Dense (g ⁻¹' range f):=(f.opensRange.isOpen.preimage g.continuous).dense ⟨v,hz⟩
    obtain ⟨t,ht,k⟩:=dense_iff_inter_open.mp e (g ⁻¹' U) (hU.preimage g.continuous) ⟨y,hx⟩
    exact ⟨g t,ht,k⟩)⟩
  exact IsSchemeTheoreticallyDominant.of_isDominant f

end SharpPeriods.PureEmbedded
