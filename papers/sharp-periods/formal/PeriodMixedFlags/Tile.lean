module

public import PeriodMixedFlags.Retraction

@[expose] public section

/-!
# A constant rank family of algebraic generators is a subbundle
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedFlags

open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison MixedComparison
open HodgeWeights (Flag Realizes fibers)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (W T : Flag P)
  {x : Schemes.Point S} {U V' : S.left.Opens}
namespace Columns
variable {D W} {C : Chart D.M} (B : Columns D W C)

def Full := ∀ x,Schemes.origin x ∈ B.O.val → rank W x ≤ B.size

variable (h : B.Full)
include h

theorem span (hx : Schemes.origin x ∈ B.O.val) : HodgeFlags.span (B.v x hx) = W x := by
  have := finite P x
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    exact (mem D W).mp (restrict D W B.k (B.allowed i)) _ hx
  rw [HodgeFlags.span,finrank_span_eq_card (B.good hx),Fintype.card_fin]
  exact h x hx

theorem spans (hx : Schemes.origin x ∈ B.O.val) :
    fibers D W x = Submodule.span ℂ (range fun i => sectionValue (B.vec i) x) := by
  let p := (D.identify.toDR x).symm
  apply Submodule.map_injective_of_injective p.injective
  rw [fibers,Submodule.map_comap_eq_of_surjective p.surjective,← B.span h hx,Submodule.map_span,← range_comp]
  apply congrArg (fun v => Submodule.span ℂ (range v))
  exact funext fun i => value D hx (B.vec i)

def tile : MixedInverseImage.Tile (fibers D W) where
  open_ := B.O.val
  ambient := C.basis.restrict B.k
  n := B.size
  vector := B.vec
  retract := B.back
  recover := B.recover
  span _ hx := B.spans h hx

theorem expansion (s : Op.sections B.O D.M) (hs : s ∈ sections D W B.O.val) :
    ∃ a : Fin B.size → B.ring,∑ i,a i • B.vec i = s := by
  let T := B.tile h
  have he := T.project le_rfl s hs
  let v : Fin B.size → B.ring := T.back le_rfl s
  change (Map.app (fibers D W).inclusion _ (T.combine le_rfl v)) = s at he
  rw [MixedInverseImage.Tile.combine,Fintype.linearCombination_apply,map_sum] at he
  refine ⟨v,Eq.trans ?_ he⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  change v i • B.vec i = v i • Stalk.cut D.M le_rfl (B.vec i)
  exact congrArg (v i • ·) (D.M.presheaf.map_id_apply _ _).symm

end Columns

end SharpPeriods.MixedFlags
