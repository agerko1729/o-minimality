module

public import PeriodBoundaryIntrinsic.Theorem
public import PeriodGeometricStrata.Points

@[expose] public section

/-!
# Relative integral homology injects under any finite closed enlargement
-/

namespace SharpPeriods.BoundaryDeligne

open Set Function Topology CategoryTheory RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Rational unmarked components on an individual complex pair
-/

section d63point

open scoped Classical Schemes AffineRings
open DeligneRationalCurves (Points locus move Valid)
open DeligneLineBetti (distinct)
open Schemes (Point affine along specMap)
open Cycles.Transport (pair)
open BoundaryCanonical (Sub Vec Probe tests tested forget contribution pulls)
open BoundaryRelative (Closed Ready Peel intrinsic check)
open BoundarySupport (Off)
variable {R:Type}[CommRing R][Algebra ℂ R]{V D:Set (Points R)}
open AlgebraicGeometry
open scoped AlgebraicGeometry RelativeBetti.Geometric
open BoundaryAffine.Fiber (Q quot)
open MarkedScheme (Pt atPt)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable [Algebra.FiniteType ℂ R](I:Ideal R)

theorem fixed (x:Pt ℂ): BoundaryAffine.Fiber.ideal R x=(⊥:Ideal R).radical:=by
  have u:RingHom.ker (atPt x)=⊥:=bot_unique fun z hz=> (atPt x).injective (hz.trans (map_zero _).symm)
  rw [BoundaryAffine.Fiber.radical,u,Ideal.map_bot]

theorem rational (h:Off ℂ I)(x:Pt ℂ):BoundaryOff.At ℂ R I x:=by
  let t:=fun J:Ideal R=>Off ℂ (I.map (Ideal.Quotient.mkₐ ℂ J).toRingHom)
  change t (BoundaryAffine.Fiber.ideal R x)
  rw [fixed x]
  exact (BoundarySupport.off_reduce R ℂ I).mpr h

variable {S:Schemes.Space}[Smooth S.hom](g:S⟶affine ℂ)(x:Point S)
local notation "H" => BoundaryAffine.site R g I x
local notation "f" => quot R (along g x)
omit [Algebra.FiniteType ℂ R] in
theorem peel:Peel f (H).marking (locus I) where
  surj:=Ideal.Quotient.mk_surjective
  locus:=(BoundaryIntrinsic.marking _ _ _ _).trans (Set.ext fun z=>BoundaryDeleting.inverse _ _ z)
  closed:=⟨I,rfl⟩
  onto z _:=by
    have t:along (BoundaryAffine.map ℂ R) z=along g x:=by
      apply (Schemes.affineHomeo ℂ).symm.injective
      exact Subsingleton.elim _ _
    obtain ⟨y,hy⟩:=BoundaryAffine.Fiber.onto R _ ⟨z,t⟩
    exact ⟨y,congrArg Subtype.val hy⟩

theorem ready (h:Off ℂ I):Ready (locus I):=by
  obtain ⟨P,hP⟩:=BoundaryIntrinsic.affine_pairs ℂ R {I} (by
    intro J hj
    rw [Finset.mem_singleton.mp hj]
    exact rational I h)
  obtain ⟨⟨U,hu⟩,⟨z,_⟩,_⟩:=GeometricStrata.partitions P (specMap (AlgHom.id ℂ ℂ))
  obtain ⟨_,_,_,t⟩:=hP U hu I (Finset.mem_singleton_self I)
  obtain ⟨a,_⟩:=t z
  exact (peel I U.enter z).ready a

end d63point

/-!
## Closed enlargements preserve geometric readiness
-/

section d63larger

open scoped Classical Schemes AffineRings
open DeligneRationalCurves (Points locus move Valid)
open DeligneLineBetti (distinct)
open Schemes (Point affine along specMap)
open Cycles.Transport (pair)
open BoundaryCanonical (Sub Vec Probe tests tested forget contribution pulls)
open BoundaryRelative (Closed Ready Peel intrinsic check)
open BoundarySupport (Off)
variable {R:Type}[CommRing R][Algebra ℂ R]{V D:Set (Points R)}
open AlgebraicGeometry
open scoped AlgebraicGeometry RelativeBetti.Geometric
open BoundaryAffine.Fiber (Q quot)
open MarkedScheme (Pt atPt)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable [Algebra.FiniteType ℂ R](I:Ideal R)
open DeligneNormalization (cut_iff)
open Schemes (cut)
theorem larger (h:Off ℂ I)(a:locus I⊆D)(e:Closed D):Ready D:=by
  obtain ⟨J,rfl⟩:=e
  have eqn:locus (I⊓J)=locus I∪locus J:=by
    ext z
    obtain ⟨v,rfl⟩:=(Schemes.affineHomeo _).surjective z
    change specMap v∈DeligneModification.mark (cut (I⊓J)) ↔ specMap v∈DeligneModification.mark (cut I) ∨ specMap v∈DeligneModification.mark (cut J)
    rw [cut_iff,cut_iff,cut_iff]
    exact (RingHom.ker_isPrime v.toRingHom).inf_le

  rw [union_eq_right.mpr a] at eqn
  rw [←eqn]
  exact ready _ (fun p hp g=>h p hp (mt (le_trans inf_le_left) g))

end d63larger

/-!
## Integral singular chains on two disjoint closed markings
-/

section d63chain

open scoped Classical
open IntegralChains Descent DeligneExcision Cycles
open DeligneFiniteMarks (arrow xmove complex_mono)
variable {X:Type}[TopologicalSpace X]{A B:Set X}{n:ℕ}

theorem split (a:IsClosed A)(b:IsClosed (B\A)) :
    L B n≤L A n⊔L (B\A) n:=by
  simp only [Descent.supported,supports,Finsupp.supported_eq_span_single]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨σ,hσ,rfl⟩
  have j:Disjoint (σ ⁻¹' Aᶜ) (σ ⁻¹' (B\A)ᶜ):=disjoint_left.mpr fun z e f=>f ⟨hσ z,e⟩
  have e:=isPreconnected_univ.subset_or_subset (a.isOpen_compl.preimage σ.continuous)
    (b.isOpen_compl.preimage σ.continuous) j (fun z _=>if t:σ z∈A then .inr (fun h=>h.2 t) else .inl t)
  rcases e with h|h
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨σ,fun z=>⟨hσ z,h (mem_univ z)⟩,rfl⟩)
  exact Submodule.mem_sup_left (Submodule.subset_span ⟨σ,fun z=>by
    by_contra ht;exact h (mem_univ z) ⟨hσ z,ht⟩,rfl⟩)

theorem disjoint (h:Disjoint A B):Disjoint (L A n) (L B n):=by
  rw [Descent.supported,Descent.supported]
  refine Submodule.disjoint_def.mpr fun v hv hw=>?_
  ext σ
  by_contra hk
  have e:σ∈v.support:=Finsupp.mem_support_iff.mpr hk
  exact disjoint_left.mp h (hv e (Classical.arbitrary _)) (hw e _)

end d63chain

/-!
## Relative integral homology injects under any finite closed enlargement
-/

section d63lift

open scoped Classical
open IntegralChains Descent DeligneExcision Cycles
open DeligneFiniteMarks (arrow xmove complex_mono)
variable {X:Type}[TopologicalSpace X]{A B:Set X}{n:ℕ}

variable (a:IsClosed A)(b:IsClosed (B\A))[DiscreteTopology (↥(B\A))]
include a b
theorem removes {c:Chain X (n+1)}(hc:c∈L B (n+1))(ht:boundary X n c∈L A n):
    ∃v∈L B (n+2),c-boundary X (n+1) v∈L A (n+1):=by
  obtain ⟨d,hd,e,he,rfl⟩:=Submodule.mem_sup.mp (split a b hc)
  have ka:boundary X n e∈L A n:=by
    rw [map_add] at ht
    exact ((L A n).add_mem_iff_right (in_bdry hd)).mp ht
  have h:Disjoint A (B\A):=disjoint_left.mpr fun _ t v=>v.2 t
  have zero:=Submodule.disjoint_def.mp (disjoint h) _ ka (in_bdry he)
  have e':=DeligneFiniteMarks.exact' e he
  rw [zero,map_zero,add_zero] at e'
  exact ⟨_,Descent.mono sdiff_subset (DeligneFiniteMarks.above e he),by rwa [e',add_sub_cancel_right]⟩

theorem lower {c:Chain X (n+1)}(e:boundary X n c∈L A _)(t:Reduces univ B c 0):
    Reduces univ A c 0:=by
  obtain ⟨u,hu⟩:=(null_iff _).mp t
  obtain ⟨v,_,hv⟩:=removes a b hu (by rwa [map_sub,squared,sub_zero])
  exact (null_iff _).mpr ⟨u+v,by rwa [map_add,sub_add_eq_sub_sub]⟩

theorem mono (h:A⊆B)(n:ℕ):Mono ((RelativeBetti.integral (n+1)).map (arrow h)):=by
  apply (ModuleCat.mono_iff_injective _).mpr
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  obtain ⟨x,rfl⟩:=DeligneExcision.onto (pair A) (n+1) z
  change (RelativeBetti.integral (n+1)).map (arrow h) _=0 at hz
  rw [← natural (n+1) (arrow h) x] at hz
  have e:=(zero_iff _).mp hz
  rw [xmove] at e
  exact (zero_iff x).mpr (lower a b x.prop e)

theorem lifts (h:A⊆B)(n:ℕ):Surjective (pull (n+1) (arrow h)):=
  LinearMap.dualMap_surjective_of_injective ((ModuleCat.mono_iff_injective _).mp (complex_mono (mono a b h n)))

end d63lift

end
end SharpPeriods.BoundaryDeligne
