module

public import PeriodHodgeFlags.Ratios
public import PeriodHodgeFlags.Specialization

@[expose] public section

/-!
# Algebraic subbundles from definable holomorphic Grassmannian coordinates
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeFlags

open AlgebraicBundle HodgeBundles HodgeComparison MixedInverseImage
open scoped AffineRings
variable {S : Schemes.Space} {M : S.left.Modules} {H : Fibers M} {C : Chart M} {r : ℕ}
variable {B : Frame H C r} {x : Schemes.Point S}

namespace Column
variable (b : Column B) (hx : x ∈ Op.locus b.U)

abbrev frame := C.basis.frame b.below
def generators (i : Fin r) := b.frame.equivFun.symm (b.coordinates i)
def retract : Op.sections b.U M →ₗ[Op.ring b.U] (Fin r → Op.ring b.U) :=
  LinearMap.pi fun i => (LinearMap.proj (b.pivot i)).comp b.frame.equivFun.toLinearMap

theorem left (i : Fin r) : b.retract (b.generators i) = Pi.single i 1 := by
  funext j
  change b.frame.equivFun (b.frame.equivFun.symm _) _ = _
  rw [LinearEquiv.apply_symm_apply,b.pick]

theorem vectors (i : Fin r) : sectionValue (b.generators i) x = vector (b.basis hx) (B.b x (b.inside hx)) b.pivot i := by
  refine (specializes C b.below hx _).trans ?_
  exact congrArg (b.basis hx).equivFun.symm (funext (b.coordinates_eq hx i))

def tile : Tile H where
  open_ := b.U.val
  ambient := C.basis.restrict b.below
  n := r
  vector := b.generators
  retract := b.retract
  recover := b.left
  span x h := by
    rw [funext (b.vectors h)]
    exact ((normalized _ _ _ (b.valid h)).trans (B.spans ..)).symm

end Column

theorem covered [Smooth S.hom] (h : DefinableHolomorphic H) : H.Covered := by
  intro z
  obtain ⟨x,_,hx⟩ := MixedStalks.specializes z (show z ∈ ⊤ from trivial)
  obtain ⟨C,r,B,hc,ha⟩ := h x
  obtain ⟨b,hb⟩ := column B ha hc
  exact ⟨b.tile,hx.mem_open b.tile.open_.isOpen hb⟩

end SharpPeriods.HodgeFlags
