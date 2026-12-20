module

public import PeriodPureEmbedded.Affine

@[expose] public section

/-! # Recovering the whole closed scheme from the homogeneous cone over a dense chart -/

noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureEmbedded
open Schemes

open Koszul SmoothProj PureProj
open PureProjective (scheme grading axes standard homogeneous generate)
attribute [local instance] MvPolynomial.gradedAlgebra
variable {m:ℕ} {B:Type} [CommRing B] [Algebra ℂ B]
variable {X:Space} (f:X⟶scheme m) [IsClosedImmersion f.left] (i:Fin m)

abbrev Q:=coordinates f i
abbrev P:=PureCone.point (Q f i)
abbrev G:=PureCone.grading (Q f i)
abbrev written:=PureProj.chartMap (G f i) (P f i) (PureCone.standard _) (basic i)

theorem units : ∀j∈(basic i).val,IsUnit (Q f i j):=by
  intro j h;rw [Finset.mem_singleton.mp h,Q,self];exact isUnit_one

abbrev test:=PureCone.affine (Q f i) (basic i) (units f i)

theorem composite : (test f i).comp ((frame (Q f i)).charts (basic i))=restrict f i:=by
  refine PureProj.pivot_ext _ _ _ _ i (PureProjection.mem i) fun j=>?_
  rw [AlgHom.comp_apply,Pair.Map.ratios]
  have h:=PureCone.ratio (Q f i) (basic i) (units f i) j i (PureProjection.mem i)
  rw [show Q f i i=1 from self f i,mul_one] at h
  exact h

theorem bijective : Bijective (test f i):=by
  refine ⟨PureCone.injective ..,fun x=>?_⟩
  obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective x
  exact ⟨_,DFunLike.congr_fun (composite f i) y⟩

abbrev rechart:Spec (.of (Ring f i))⟶(Model (Q f i)).left:=(specMap (test f i)).left ≫ written f i

theorem common : rechart f i ≫ (immersion (Q f i)).left=inc f i ≫ f.left:=by
  change ((specMap (test f i)).left ≫ chartMap _ _ _ _) ≫ (frame (Q f i)).scheme _ _=_
  rw [Category.assoc,square,←Category.assoc]
  change (specMap (test f i) ≫ specMap _).left ≫ _=_
  rw [←spec_comp,composite]
  exact (part f i).square.w

variable [AlgebraicGeometry.IsIntegral X.left] [Nonempty (Spec (.of (Ring f i)))]

set_option maxHeartbeats 800000 in
theorem dominates : IsSchemeTheoreticallyDominant (written f i):=by
  have:=domain f i
  have:IsDomain (PureCone.Ring (Q f i)):=inferInstance
  have a:P f i i≠0:=by
    intro t
    have h:=congrArg (PureCone.ev (Q f i)) t
    rw [PureCone.evaluate,show Q f i i=1 from self f i,map_zero] at h
    exact one_ne_zero h
  exact dense (p:=P f i) (𝒜:=G f i) (PureCone.standard (Q f i)) (PureCone.homogeneous (Q f i)) (PureCone.onto (Q f i)) a

theorem embedding : IsSchemeTheoreticallyDominant (rechart f i):=by
  have:=dominates f i
  let e:=AlgEquiv.ofBijective _ (bijective f i)
  have:IsIso (specMap (test f i)).left:=PureProj.isIso (P f i) (basic i) e
  exact inferInstanceAs (IsSchemeTheoreticallyDominant ((specMap (test f i)).left ≫ written f i))

theorem embedded : Nonempty (Model (Q f i) ≅ X):=by
  have:=embedding f i
  have:IsDominant (inc f i):=⟨(inc f i).opensRange.isOpen.dense (range_nonempty _)⟩
  have:=IsSchemeTheoreticallyDominant.of_isDominant (inc f i)
  exact ⟨identify (immersion (Q f i)) f (equal (immersion (Q f i)) f (rechart f i) (inc f i) (common f i))⟩

end SharpPeriods.PureEmbedded
