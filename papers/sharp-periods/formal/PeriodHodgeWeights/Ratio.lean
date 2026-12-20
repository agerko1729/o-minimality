module

public import PeriodHodgeWeights.Basis
public import PeriodSpecializationSheaf.Restriction
public import PeriodMixedStalks.Functions

@[expose] public section

/-!
# Regular elimination coefficients on principal opens
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeWeights

open AlgebraicBundle GeometricPeriods MixedComparison Hodge
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S}
  (D : Image P) {x y : Schemes.Point S} {r : ℕ}
open HodgeComparison HodgeBundles
variable (W : Flag P) (C : Chart D.M) (f : Fin r → Fin C.r)
variable (hw : RationalFlat W) (hf : DefinableFrames D.F)

def entry (g : Fin r → Fin C.r) : C.ring := (regular D hw C f g hf).choose

theorem at_entry (g : Fin r → Fin C.r) (hx : x ∈ Op.locus C.U) :
    MixedStalks.scalar x hx (entry D W C f hw hf g) = product D W C f g x :=
  (Stalk.char_germ x C.U hx _).trans ((regular D hw C f g hf).choose_spec.1 x hx).symm

abbrev leading := entry D W C f hw hf f
abbrev patch := Op.basic C.U (leading D W C f hw hf)

theorem patch_iff (hx : x ∈ Op.locus C.U) :
    x ∈ Op.locus (patch D W C f hw hf) ↔ product D W C f f x ≠ 0 := by
  rw [← at_entry D W C f hw hf f hx]
  exact MixedStalks.basic x hx _

abbrev scale := SpecializationSheaf.loc C.U (leading D W C f hw hf)

def ratio (g : Fin r → Fin C.r) : Op.ring (patch D W C f hw hf) :=
  ((SpecializationSheaf.unit C.U (leading D W C f hw hf)).unit⁻¹ : _ˣ) *
    scale D W C f hw hf (entry D W C f hw hf g)

theorem ratio_eq (g : Fin r → Fin C.r) :
    scale D W C f hw hf (leading D W C f hw hf) * ratio D W C f hw hf g =
      scale D W C f hw hf (entry D W C f hw hf g) := by
  unfold ratio
  rw [← mul_assoc,IsUnit.mul_val_inv,one_mul]

theorem at_ratio (hx : x ∈ Op.locus (patch D W C f hw hf))
    {b : Fin r → Dual D.M x} (h : Fits D W b) (g : Fin r → Fin C.r) :
    MixedStalks.scalar x hx (ratio D W C f hw hf g) =
      (minor D C f b).det⁻¹ * (minor D C g b).det := by
  have hk := Op.basic_le C.U (leading D W C f hw hf)
  have hu : x ∈ Op.locus C.U := hk hx
  have hn := (patch_iff D W C f hw hf hu).mp hx
  have he (s : Fin r → Fin C.r) :
      MixedStalks.scalar x hx (scale D W C f hw hf (entry D W C f hw hf s)) =
        product D W C f s x :=
    (MixedStalks.restrict_scalar x hk hx _).trans (at_entry D W C f hw hf s hu)
  have ht := congrArg (MixedStalks.scalar x hx) (ratio_eq D W C f hw hf g)
  rw [map_mul,he f,he g,product_eq D W C f f h,product_eq D W C f g h] at ht
  rw [product_eq D W C f f h] at hn
  apply mul_left_cancel₀ hn
  rw [ht,value,value,mul_assoc,mul_inv_cancel_left₀ (left_ne_zero_of_mul hn)]

end SharpPeriods.HodgeWeights
