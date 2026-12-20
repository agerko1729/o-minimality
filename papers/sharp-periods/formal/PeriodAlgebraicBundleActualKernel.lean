module

public import PeriodAlgebraicBundleActualPairing
public import PeriodGeometricStrata.Points

@[expose] public section

/-! # Simultaneous horizontal realizations in all cohomological degrees -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualKernel
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleActualBase (family)
open AlgebraicBundleActualChange (restrict)
open AlgebraicBundleSheaf (intrinsic source read gauss)
open AlgebraicBundleRestriction (forward)
open AlgebraicBundleInverse (at' sections Inverse)
attribute [local instance] AlgebraicBundleActualBase.loc AlgebraicBundleActualBase.sep AlgebraicBundleActualSections.compact

open RelativeBetti.Geometric (Piece Partition Supports)
open AlgebraicBundleActualSections (Identifies Parallel)
open scoped AffineArithmetic
variable {X Y S:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left] (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left]
    [LocallyOfFiniteType p.left] [IsSeparated p.left]

structure Models where
  P : Partition S univ
  stable (j:↥P.pieces) : RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ p j.val.enter) (pullMap p j.val.enter i))
  D (j:↥P.pieces) (k:ℕ) : Image (family p i k j.val.enter (stable j))
  regular : ∀j k, RegularSingular (D j k).F

theorem exists_models : Nonempty (Models p i) := by
  obtain ⟨P,h⟩ := AlgebraicBundleActualSections.all p i
  have hs (j:↥P.pieces) := ((h _ j.prop).2 _ j.val.enter Subset.rfl).choose
  exact ⟨⟨P,hs,fun j k=>GeometricGlobal.image (family p i k j.val.enter (hs j)) 0,
      fun j k=>GeometricGlobal.regular (family p i k j.val.enter (hs j)) 0⟩⟩

namespace Models
variable {p i} (E:Models p i) (k:ℕ) (j:↥E.P.pieces)
abbrev dst := forward (M:=(E.D j k).M) j.val.enter
def arrow : source p i k ⟶ E.dst k j := AlgebraicBundleActualSections.map _ (E.regular j k)
theorem computes : Identifies (E.D j k) (E.arrow k j) := AlgebraicBundleActualSections.identifies _ _
theorem derivative : Parallel (E.D j k) (E.arrow k j) :=
  AlgebraicBundleActualSections.horizontal _ (E.regular j k) (E.computes k j)
variable (V:S.left.Opens)
/-- Restrict the original classes to the regular realizations on every stratum. -/
def record : Γ(source p i k,V) →ₗ[Γ(S.left,V)] (∀j:↥E.P.pieces,Γ(E.dst k j,V)) :=
  LinearMap.pi (fun j=>(E.arrow k j).val.app (Opposite.op V) |>.hom)
end Models

end SharpPeriods.AlgebraicBundleActualKernel


end

/-! ## Detecting the original integration functional on every fiber -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualKernel
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleActualBase (family)
open AlgebraicBundleActualChange (restrict)
open AlgebraicBundleSheaf (intrinsic source read gauss)
open AlgebraicBundleRestriction (forward)
open AlgebraicBundleInverse (at' sections Inverse)
attribute [local instance] AlgebraicBundleActualBase.loc AlgebraicBundleActualBase.sep AlgebraicBundleActualSections.compact

open RelativeBetti.Geometric (Piece Partition Supports)
open AlgebraicBundleActualSections (Identifies Parallel)
open scoped AffineArithmetic
variable {X Y S:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left] (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left]
    [LocallyOfFiniteType p.left] [IsSeparated p.left]

variable (k:ℕ) (V:S.left.Opens)
def Same (v w:Γ(source p i k,V)) := ∀x:Point S,origin x∈V →
   values (read p i k V v) x=values (read p i k V w) x
namespace Models
variable {p i k V} (E:Models p i) (v w:Γ(source p i k,V))
theorem equal : E.record k V v=E.record k V w ↔ Same p i k V v w := by
  constructor
  · intro h x hx
    obtain ⟨j,⟨t,rfl⟩,_⟩ := GeometricStrata.partitions E.P x
    have hj : (E.arrow k j).app V v=(E.arrow k j).app V w := congrFun h j
    apply LinearMap.ext
    intro y
    obtain ⟨a,rfl⟩ := (rebase p i k j.val.enter t).surjective y
    have eq := congrArg (fun z:Γ((E.D j k).M,j.val.enter.left ⁻¹ᵁ V)=>(E.D j k).period z t a) hj
    exact ((E.computes k j V v t hx a).symm.trans eq).trans (E.computes k j V w t hx a)
  intro h
  funext j
  apply AlgebraicBundleActualBase.unique (E.D j k) (read p i k V v) (E.computes k j V v)
  intro x hx b
  exact (E.computes k j V w x hx b).trans
    (DFunLike.congr_fun (h (along j.val.enter x) hx).symm (rebase p i k j.val.enter x b))
theorem kernel : v∈(E.record k V).ker ↔ ∀x:Point S,origin x∈V → values (read p i k V v) x = 0 := by
  have t (x:Point S) (hx:origin x∈V) : values (read p i k V 0) x=0 := by
    rw [map_zero]
    exact map_zero (LocalClass.evaluate p i k x hx)
  change E.record k V v=0 ↔ _
  rw [← map_zero (E.record k V),E.equal]
  exact ⟨fun h x hx=>(h x hx).trans (t x hx),fun h x hx=>(h x hx).trans (t x hx).symm⟩
end Models

end SharpPeriods.AlgebraicBundleActualKernel


end

/-! ## Mutually inverse maps between the images in any two choices of regular models -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualKernel
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleActualBase (family)
open AlgebraicBundleActualChange (restrict)
open AlgebraicBundleSheaf (intrinsic source read gauss)
open AlgebraicBundleRestriction (forward)
open AlgebraicBundleInverse (at' sections Inverse)
attribute [local instance] AlgebraicBundleActualBase.loc AlgebraicBundleActualBase.sep AlgebraicBundleActualSections.compact

open RelativeBetti.Geometric (Piece Partition Supports)
open AlgebraicBundleActualSections (Identifies Parallel)
open scoped AffineArithmetic
variable {X Y S:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left] (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left]
    [LocallyOfFiniteType p.left] [IsSeparated p.left]

variable (k:ℕ) (V:S.left.Opens)
abbrev Src := Γ(source p i k,V)
def vanishing : Submodule Γ(S.left,V) (Src p i k V) :=
  ⨅ (x:Point S) (hx:origin x∈V),(LocalClass.evaluate p i k x hx).ker.comap (read p i k V).toLinearMap
abbrev quotient := (Src p i k V) ⧸ vanishing p i k V
namespace Models
variable {p i} (E:Models p i)
theorem zeroSet : (E.record k V).ker=vanishing p i k V := by
  ext v
  simp only [vanishing,Submodule.mem_iInf]
  exact E.kernel v
abbrev range := (E.record k V).range
variable (v:Src p i k V)
def entry : E.range k V := ⟨E.record k V v,v,rfl⟩
def equiv : quotient p i k V ≃ₗ[Γ(S.left,V)] E.range k V :=
  (Submodule.quotEquivOfEq _ _ (E.zeroSet k V).symm).trans (E.record k V).quotKerEquivRange
theorem represents : E.equiv k V ((vanishing p i k V).mkQ v) = E.entry k V v := by
  apply Subtype.ext
  rfl
theorem unique : ∃!f:quotient p i k V ≃ₗ[Γ(S.left,V)] E.range k V,
    ∀v:Src p i k V,f ((vanishing p i k V).mkQ v)=E.entry k V v := by
  refine ⟨E.equiv k V,E.represents k V,fun f hf=>?_⟩
  apply LinearEquiv.ext; intro a
  obtain ⟨v,rfl⟩ := (vanishing p i k V).mkQ_surjective a
  exact (hf v).trans (E.represents k V v).symm
variable (B:Models p i)
theorem canonical : ∃!f:E.range k V ≃ₗ[Γ(S.left,V)] B.range k V,
    ∀v:Src p i k V,f (E.entry k V v)=B.entry k V v := by
  let f := (E.equiv k V).symm.trans (B.equiv k V)
  have hf (v:Src p i k V) : f (E.entry k V v)=B.entry k V v := by
    unfold f
    rw [LinearEquiv.trans_apply,←E.represents,LinearEquiv.symm_apply_apply,B.represents]
  refine ⟨f,hf,fun g hg=>?_⟩
  apply LinearEquiv.ext;intro y
  obtain ⟨v,hv⟩ := y.prop
  have s : E.entry k V v=y := Subtype.ext hv
  rw [←s,hf,hg]
end Models

end SharpPeriods.AlgebraicBundleActualKernel


end

/-! ## Derivatives tangent to the strata preserve the common kernel -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualKernel
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleActualBase (family)
open AlgebraicBundleActualChange (restrict)
open AlgebraicBundleSheaf (intrinsic source read gauss)
open AlgebraicBundleRestriction (forward)
open AlgebraicBundleInverse (at' sections Inverse)
attribute [local instance] AlgebraicBundleActualBase.loc AlgebraicBundleActualBase.sep AlgebraicBundleActualSections.compact

open RelativeBetti.Geometric (Piece Partition Supports)
open AlgebraicBundleActualSections (Identifies Parallel)
open scoped AffineArithmetic
variable {X Y S:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left] (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left]
    [LocallyOfFiniteType p.left] [IsSeparated p.left]

open AlgebraicBundle (Op)
open AlgebraicBundleSheaf.Site (Derv)
namespace Models
variable {p i} (E:Models p i) (V:Op S) (v:Derv V)
def Tangent := ∀ (j:↥E.P.pieces) (x:Point j.val.space),origin x∈j.val.enter.left ⁻¹ᵁ V.val →
    ∃(W:Op j.val.space) (e:W.val≤j.val.enter.left ⁻¹ᵁ V.val) (w:Derv W),
      origin x ∈ W.val ∧ AlgebraicBundleActualSections.Related e v w
theorem preserves (h:E.Tangent V v) (k:ℕ) (z:Src p i k V.val) (hz:z∈vanishing p i k V.val) :
    ((AlgebraicBundleSheaf.connection p i k).affine V).apply v z∈vanishing p i k V.val := by
  let y := ((AlgebraicBundleSheaf.connection p i k).affine V).apply v z
  rw [←E.zeroSet] at hz ⊢
  change E.record k V.val z=0 at hz
  change E.record k V.val y=0
  funext j
  let A := j.val.enter.left ⁻¹ᵁ V.val
  let D := E.D j k
  let m := E.arrow k j
  have e : (show Γ(D.M,A) from m.app V.val z)=0 := congrFun hz j
  change (show Γ(D.M,A) from m.app V.val y)=0
  apply RationalMorphism.separates
  intro x hx b
  obtain ⟨W,l,w,hx',hr⟩ := h j x hx
  have eq : at' m l z=0 := (congrArg (AlgebraicBundle.Stalk.cut D.M l) e).trans (map_zero _)
  have eq' : at' m l y=0 := by
    have he := (E.derivative k j V W l v w hr z).symm
    change at' m l y=(D.F.affine W).apply w (at' m l z) at he
    rw [he,eq,map_zero]
  have t : AlgebraicBundle.Stalk.cut D.M l (m.app V.val y)=AlgebraicBundle.Stalk.cut D.M l 0 :=
    eq'.trans (map_zero _).symm
  exact (b.restrict l hx' _).symm.trans ((congrArg b.eval t).trans (b.restrict l hx' _))
end Models

end SharpPeriods.AlgebraicBundleActualKernel


end

/-! ## Faithful quotient of the original integration pairing -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualKernel
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleActualBase (family)
open AlgebraicBundleActualChange (restrict)
open AlgebraicBundleSheaf (intrinsic source read gauss)
open AlgebraicBundleRestriction (forward)
open AlgebraicBundleInverse (at' sections Inverse)
attribute [local instance] AlgebraicBundleActualBase.loc AlgebraicBundleActualBase.sep AlgebraicBundleActualSections.compact

open RelativeBetti.Geometric (Piece Partition Supports)
open AlgebraicBundleActualSections (Identifies Parallel)
open scoped AffineArithmetic
variable {X Y S:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left] (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left]
    [LocallyOfFiniteType p.left] [IsSeparated p.left]

def Conclusion := Nonempty (Models p i) ∧ ∀(E:Models p i) (k:ℕ),
    (∀j,Identifies (E.D j k) (E.arrow k j) ∧ Parallel (E.D j k) (E.arrow k j)) ∧
    (∀V:S.left.Opens,
      (∀z:Src p i k V,z∈(E.record k V).ker ↔ ∀x:Point S,origin x∈V → values (read p i k V z) x=0) ∧
      (∃!f:quotient p i k V ≃ₗ[Γ(S.left,V)] E.range k V,
          ∀z:Src p i k V,f ((vanishing p i k V).mkQ z)=E.entry k V z) ∧
      ∀B:Models p i,∃!f:E.range k V ≃ₗ[Γ(S.left,V)] B.range k V,∀z,f (E.entry k V z)=B.entry k V z) ∧
    ∀(V:AlgebraicBundle.Op S) (d:AlgebraicBundleSheaf.Site.Derv V),E.Tangent V d →
      ∀z∈vanishing p i k V.val,((AlgebraicBundleSheaf.connection p i k).affine V).apply d z∈vanishing p i k V.val
theorem all : Conclusion p i :=
  ⟨exists_models p i,fun E k=>⟨fun j=>⟨E.computes k j,E.derivative k j⟩,
     fun V=>⟨fun z=>E.kernel z,E.unique k V,fun B=>E.canonical k V B⟩,
     fun V d h z a=>E.preserves V d h k z a⟩⟩
def Claims := ∀{X Y S:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left] [LocallyOfFiniteType p.left] [IsSeparated p.left], Conclusion p i
theorem verified : Claims := @all

end SharpPeriods.AlgebraicBundleActualKernel
