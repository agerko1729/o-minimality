module

public import PeriodBoundaryDegrees.Theorem

@[expose] public section

/-!
# Change of marking by finitely many isolated points
-/

namespace SharpPeriods.BoundaryIsolated

open Set Function Topology CategoryTheory RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Adding isolated points preserves positive degree integral homology
-/

section d69iso

open scoped Classical
open IntegralChains Descent DeligneExcision Cycles
open DeligneFiniteMarks (arrow xmove complex_mono)
variable {X:Type}[TopologicalSpace X]{A B:Set X}{n:ℕ}
open BoundaryDeligne (disjoint split)

/-- Changing a relative subset by isolated points preserves integral
homology in positive degrees. -/
structure Extra (A B:Set X):Prop where
  sub:A⊆B
  closed:IsClosed A
  finite:(B\A).Finite
  op:IsOpen (B\A)

namespace Extra
variable [T1Space X](e:Extra A B)
include e
theorem adjusted (c:Chain X (n+1))(h:boundary X n c∈L B n):
    ∃v∈L B (n+1),boundary X n (c-v)∈L A n:=by
  let Z:=B\A
  have za:IsClosed Z:=e.finite.isClosed
  have zb:IsClosed Zᶜ:=e.op.isClosed_compl
  have d:L (Set.univ:Set X) (n+1)≤L Z (n+1)⊔L Zᶜ (n+1):=by
    simpa only [←compl_eq_univ_sdiff] using split (B:=Set.univ) (n:=n+1) za (by rwa [←compl_eq_univ_sdiff])
  obtain ⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp (d (in_all c))
  have had:=Descent.mono (show Z⊆B from sdiff_subset) ha
  refine ⟨a,had,?_⟩
  rw [add_sub_cancel_left]
  rw [map_add] at h
  have hz:=in_meet (((L B n).add_mem_iff_right (in_bdry had)).mp h) (in_bdry hb)
  exact Descent.mono (fun x v=>by by_contra ht;exact v.2 ⟨v.1,ht⟩) hz

theorem iso (n:ℕ):IsIso ((RelativeBetti.integral (n+1)).map (arrow e.sub)):=by
  have:=e.finite.to_subtype
  have hd:=BoundaryDeligne.mono e.closed e.finite.isClosed e.sub n
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨(ModuleCat.mono_iff_injective _).mp hd,?_⟩
  intro z
  obtain ⟨y,rfl⟩:=DeligneExcision.onto (pair B) (n+1) z
  let c:Chain X (n+1):=y.val
  obtain ⟨v,hv,t⟩:=e.adjusted c y.prop
  let a:cycle (pair A) (n+1):=⟨c-v,t⟩
  refine ⟨cl _ _ a,(natural _ _ a).symm.trans ((same y (moved _ (arrow e.sub) a)).mpr ?_).symm⟩
  rw [xmove]
  change Reduces univ B c (c-v)
  exact ⟨0,in_all _,by rwa [map_zero,sub_zero,sub_sub_cancel]⟩
end Extra

end d69iso

/-!
## Intrinsic filtrations of the mixed system under addition of isolated points
-/

section d69agr

open scoped Classical Schemes AffineRings
open DeligneRationalCurves (Points locus move Valid)
open DeligneLineBetti (distinct)
open Schemes (Point affine along specMap)
open Cycles.Transport (pair)
open BoundaryCanonical (Sub Vec Probe tests tested forget contribution pulls)
open BoundaryRelative (Closed Ready Peel intrinsic check)
open BoundarySupport (Off)
variable {R:Type}[CommRing R][Algebra ℂ R]{V D:Set (Points R)}
open DeligneFiniteMarks (arrow)
open BoundaryRelative (intrinsic)
open BoundaryVanish (Higher)

namespace Extra
variable (e:Extra V D)
include e
theorem exact' (n:ℕ):IsIso ((integral (n+1)).map (arrow e.sub)):=by
  let _:=DeligneModification.hausdorff (affine R)
  exact e.iso n

abbrev compare:=DeligneExcision.dual (arrow e.sub) 1 (e.exact' 0)
theorem smaller (h:Higher D):Higher V:=by
  intro k
  have:=h k
  exact (DeligneExcision.dual _ (k+2) (e.exact' (k+1))).symm.injective.subsingleton

theorem into (b:Bool):intrinsic D b≤(intrinsic V b).comap e.compare.toLinearMap:=by
  intro v hv
  apply check.mpr
  intro U hU w
  let K:=U∪D
  have hf:(K\D).Finite:=hU.subset (fun _ ⟨a,h⟩=>⟨Or.resolve_right a h,fun v=>h (e.sub v)⟩)
  have ht:D⊆K:=subset_union_right
  obtain ⟨z,hz,rfl⟩:=check.mp hv K hf ht
  have n:arrow e.sub≫arrow ht=arrow (e.sub.trans ht):=by ext <;>rfl
  have a:=BettiModel.compound (arrow e.sub) (arrow ht) 1 z
  rw [n] at a
  exact a ▸ BoundaryCanonical.weaker w subset_union_left b ⟨z,hz,rfl⟩

theorem image (b:Bool):(intrinsic D b).map e.compare.toLinearMap=intrinsic V b:=by
  apply le_antisymm (Submodule.map_le_iff_le_comap.mpr (e.into b))
  intro v hv
  refine ⟨e.compare.symm v,check.mpr (fun K hk h=>?_ ),e.compare.apply_symm_apply _⟩
  have q:(K\V).Finite:=(hk.union e.finite).subset (fun x hx=>if a:x∈D then
    .inr ⟨a,hx.2⟩ else .inl ⟨hx.1,a⟩)
  obtain ⟨z,hz,hi⟩:=check.mp hv K q (e.sub.trans h)
  refine ⟨z,hz,e.compare.eq_symm_apply.mpr ?_⟩
  have n:arrow e.sub≫arrow h=arrow (e.sub.trans h):=by ext <;>rfl
  exact (BettiModel.compound (arrow e.sub) (arrow h) 1 z).symm.trans
    ((congrArg (fun f=>pull 1 f z) n).trans hi)

theorem ready [Algebra.FiniteType ℂ R](h:Closed V)(r:Ready D):Ready V:=by
  refine ⟨h.full,?_,?_⟩
  · rw [←e.image]
    have hf:MapsTo e.compare.toLinearMap (lattice (pair D) 1) (lattice (pair V) 1):=
      fun _ t=>integral_pull 1 (arrow e.sub) t
    exact DeligneRationalCurves.rational _ hf r.rational
  rw [←e.image,←e.image]
  exact Submodule.isCompl_map e.compare r.compl

theorem computes (r:Ready D)(s:Ready V)(k:ℤ):
    (r.mixed.W k).map e.compare.toLinearMap=s.mixed.W k ∧
    (r.mixed.F k).map e.compare.toLinearMap=s.mixed.F k:=by
  have h:=(BoundaryDeligne.restricts r s e.sub).identifies e.compare.surjective k
  exact ⟨h.2,h.1⟩
end Extra

end d69agr

/-!
## Change of marking by finitely many isolated points
-/

section d69cert

open scoped Classical Schemes AffineRings
open DeligneRationalCurves (Points locus move Valid)
open DeligneLineBetti (distinct)
open Schemes (Point affine along specMap)
open Cycles.Transport (pair)
open BoundaryCanonical (Sub Vec Probe tests tested forget contribution pulls)
open BoundaryRelative (Closed Ready Peel intrinsic check)
open BoundarySupport (Off)
variable {R:Type}[CommRing R][Algebra ℂ R]{V D:Set (Points R)}
open DeligneFiniteMarks (arrow)
open BoundaryRelative (intrinsic)
open BoundaryVanish (Higher)

structure Claims:Prop where
  homology:∀{X:Type}[TopologicalSpace X][T1Space X]{A B:Set X}(e:Extra A B)(n:ℕ),
    IsIso ((integral (n+1)).map (arrow e.sub))
  mixed:∀{R:Type}[CommRing R][Algebra ℂ R][Algebra.FiniteType ℂ R]{V D:Set (Points R)}
    (e:Extra V D),Closed V→∀r:Ready D,∃s:Ready V,∀k,
      (r.mixed.W k).map e.compare.toLinearMap=s.mixed.W k ∧ (r.mixed.F k).map e.compare.toLinearMap=s.mixed.F k

theorem verified:Claims:=⟨fun v=>v.iso,fun e h r=>⟨e.ready h r,e.computes r _⟩⟩

end d69cert

end
end SharpPeriods.BoundaryIsolated
