module

public import PeriodHodgeFlags.Columns

@[expose] public section

/-!
# Regular coordinates of the normalized frame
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

abbrev scale := SpecializationSheaf.loc C.U b.denom

def ratio (g : Indices C r) : Op.ring b.U :=
  ((SpecializationSheaf.unit C.U b.denom).unit⁻¹ : _ˣ) * b.scale (b.val g)

theorem multiple (g : Indices C r) : b.scale b.denom * b.ratio g = b.scale (b.val g) := by
  unfold ratio
  rw [← mul_assoc,IsUnit.mul_val_inv,one_mul]

theorem ratio_eq (g : Indices C r) :
    MixedStalks.scalar x hx (b.ratio g) = B.minor x (b.inside hx) g / B.minor x (b.inside hx) b.pivot := by
  have hm := congrArg (MixedStalks.scalar x hx) (b.multiple g)
  have he (a : C.ring) : MixedStalks.scalar x hx (b.scale a) = MixedStalks.scalar x (b.inside hx) a :=
    MixedStalks.restrict_scalar x b.below hx a
  rw [map_mul,he,he] at hm
  rw [eq_div_iff (b.valid hx)]
  apply mul_left_cancel₀ ((MixedStalks.basic x (b.inside hx) b.denom).mp hx)
  rw [← mul_assoc,hm]
  exact b.proportional x (b.inside hx) g b.pivot

abbrev basis := Map.Frame.basis x C.basis (b.inside hx)

def coordinates (i : Fin r) (j : Fin C.r) : Op.ring b.U :=
  if j ∈ range b.pivot then if j = b.pivot i then 1 else 0 else b.ratio (update b.pivot i j)

theorem pick (i k : Fin r) : b.coordinates i (b.pivot k) = (Pi.single i 1 : Fin r → Op.ring b.U) k := by
  simp [coordinates,b.injective.eq_iff,Pi.single_apply]

theorem coordinates_eq (i : Fin r) (j : Fin C.r) :
    MixedStalks.scalar x hx (b.coordinates i j) = coeff (b.basis hx) (B.b x (b.inside hx)) b.pivot i j := by
  by_cases h : j ∈ range b.pivot
  · obtain ⟨k,rfl⟩ := h
    rw [pick,pivot_row _ _ _ (b.valid hx)]
    by_cases he : i = k <;> simp [he]
  rw [coordinates,ite_eq_right h,ratio_eq]
  rfl

end Column

end SharpPeriods.HodgeFlags
