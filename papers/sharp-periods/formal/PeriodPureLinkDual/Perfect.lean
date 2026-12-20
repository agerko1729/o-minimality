module

public import PeriodPureLinkDual.Algebra

@[expose] public section

/-! # Perfect cup duality between the relative and open groups -/

noncomputable section
open Filter Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLinkDual
open PureLink
open Cycles.Chains Cycles.Transport PureGerms PureDisk PureCup
open PureHigher (In EqIn)
open RelativeBetti (lattice)
variable {X Y:TopCat.{0}} {n:ℕ} {D:Set X} {x:X} {a b:X→ℂ}

variable {f g:Raw X 1}{u u':Rel D}{v v':Open D}

variable {f' g':Raw X 1} {t t':V X 2}
local notation "B" => PureCup.prod

open PureMeridian (IntVal)
open PureMarks (System)
variable {A:Atlas X} {M:Finset X}(S:System A M)

open PureRiemann (Oriented Z2)
variable [CompactSpace X][T2Space X][Module.Finite ℤ (RelativeBetti.HZ (P X) 1)]
    {z:Z2 X}(h:Oriented (periods A) z)
local notation "d" => (M:Set X)
local notation "C" => curve S
local notation "K" => DeligneRelativeCup.strip d 1

def toDual (z:Z2 X):Open d→ₗ[ℂ]Module.Dual ℂ (Rel d):=
  (LinearMap.compRight ℂ (PureRiemann.eval z)).comp (C).cup.flip

include h in
theorem injective:Function.Injective (toDual S z):=by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have w (u:Rel d):(C).cup u v=0:=by
    apply h.1.detect
    rw [map_zero]
    exact DFunLike.congr_fun hv u
  obtain ⟨s,rfl⟩:=(PureLinkEndpoint.kernel S v).mp (fun u _=>w u)
  have:=M.finite_toSet.to_subtype
  have n:s=0:=by
    refine nondegenerate h.2 fun x=>?_
    obtain ⟨u,rfl⟩:=DeligneFiniteMarks.surjective (empty_subset d) x
    change PureRiemann.eval z (PureCup.cup X ((K) u) s)=0
    rw [←(C).absolute,show cut _ 1 s=PureMarks.res M s from rfl,w,map_zero]
  rw [n,map_zero]

variable [Module.Finite ℂ (Rel (M:Set X))][Module.Finite ℤ (RelativeBetti.HZ (P (PureMarks.Space M)) 1)]
  [PathConnectedSpace X](r:PureOpen.Result S)
include h r in
theorem equalRank:Module.finrank ℂ (Open d)=Module.finrank ℂ (Rel d):=by
  have:=M.finite_toSet.to_subtype
  have n:Module.finrank ℂ (PurePairLattice.Endpoints d)=M.card-1:=by
    let _:=M.finite_toSet.fintype
    rw [PurePairLattice.rank d (fun a b=>PathConnectedSpace.joined a.val b.val),Set.fintypeCard_eq_ncard,Set.ncard_coe_finset]
  rw [←(K).finrank_range_add_finrank_ker,LinearMap.range_eq_top.mpr (show Function.Surjective (K) from DeligneFiniteMarks.surjective (empty_subset d)),finrank_top]
  exact r.betti.trans (congrArg₂ (·+·) h.2.half.symm n.symm)

include h r in
theorem perfect:Function.Bijective (toDual S z):=by
  have:=RationalHodge.finite (PureRiemann.full (PureMarks.Space M))
  have k:Module.finrank ℂ (Open d)=Module.finrank ℂ (Module.Dual ℂ (Rel d)):=
    (equalRank S h r).trans Subspace.dual_finrank_eq.symm
  exact ⟨injective S h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank k).mp (injective S h)⟩

def dual:Open d≃ₗ[ℂ]Module.Dual ℂ (Rel d):=LinearEquiv.ofBijective _ (perfect S h r)

theorem kernel:(PureMarks.res M).range=ann (dual S h r) (K).ker:=by
  ext v
  rw [test,←PureLinkEndpoint.kernel S v]
  exact ⟨fun p u a=>(congrArg (PureRiemann.eval z) (p u a)).trans (map_zero _),
    fun p u a=>h.1.detect ((p u a).trans (map_zero _).symm)⟩

end SharpPeriods.PureLinkDual
