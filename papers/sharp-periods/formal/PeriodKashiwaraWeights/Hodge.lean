module

public import PeriodKashiwaraWeights.Relative
public import PeriodMixedSubobjects.Theorem

@[expose] public section

/-!
# Compatibility with Hodge filtration and the relative monodromy steps
-/

noncomputable section

namespace SharpPeriods.KashiwaraWeights

open Set Function Module
open scoped Classical
set_option autoImplicit false

open KashiwaraGlue (Flag Bounded Relative glue)
open MixedSubobjects (System Maps)
open KashiwaraGlue (Data Support)
variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    {H : System V} {J : System E} {f : V →ₗ[ℂ] E} {g : E →ₗ[ℂ] V} {W : Flag ℂ V}



structure HodgeData (H : System V) (J : System E) (f : V →ₗ[ℂ] E) (g : E →ₗ[ℂ] V) (W : Flag ℂ V) : Prop where
  relative : Relative (g.comp f) W H.M
  can : Maps H J f 0
  var : Maps J H g 1
  weight : ∀ k,H.Sub (W k)
  finite : H.X.Finite
  finite' : J.X.Finite

namespace HodgeData
variable (h : HodgeData H J f g W)
include h
theorem data : Data f g W H.M J.M :=
  ⟨h.relative,J.bounded,by simpa using h.can.weight,by simpa using h.var.weight⟩

theorem punctual (k : ℤ) : J.Sub (KashiwaraGlue.supported g W J.M k) :=
  (J.weight_sub k).inf (h.var.comap (h.weight _))

theorem sub (k : ℤ) : J.Sub (glue f g W J.M k) := by
  rw [h.data.sharper]
  exact (h.can.map (h.weight _)).sup (h.punctual k)

theorem hodge (s : Bool) (p k : ℤ) :
    J.F s p⊓glue f g W J.M k =
      (H.F s p⊓W (k-1)).map f ⊔ J.F s p⊓KashiwaraGlue.supported g W J.M k := by
  rw [h.data.sharper,(h.can.map (h.weight _)).distrib _ _ (h.punctual _),
    h.can.strict s p (h.weight _),sub_zero]

theorem joint (s : Bool) (p i k : ℤ) :
    J.F s p⊓(J.M i⊓glue f g W J.M k) =
      (H.F s p⊓(H.M i⊓W (k-1))).map f ⊔ J.F s p⊓(J.M i⊓KashiwaraGlue.supported g W J.M k) := by
  rw [h.data.sharper,(h.can.map (h.weight _)).distrib_joint h.finite' (h.punctual _),
    h.can.joint h.finite (h.weight _),sub_zero,mul_zero,sub_zero]

theorem interval (k l : ℤ) (t : k≤l) (j : ℤ) :
    DeligneGeometry.Opposed (KashiwaraLimit.flags J.X (glue f g W J.M k) (glue f g W J.M l))
      (KashiwaraLimit.grade J.M (glue f g W J.M k) (glue f g W J.M l)) j :=
  (MixedSubobjects.quotient (h.sub _) (h.sub _) (h.data.bounded.mono t) j).2

theorem graded_direct (k : ℤ) (s : Bool) (p : ℤ) :
    J.F s p⊓(glue f g W J.M k⊓(W (k-2)).comap g) =
    (J.F s p⊓glue f g W J.M (k-1)) ⊔ (J.F s p⊓KashiwaraGlue.supported g W J.M k) := by
  rw [h.data.point,(h.sub _).distrib _ _ (h.punctual _)]
end HodgeData


end SharpPeriods.KashiwaraWeights
