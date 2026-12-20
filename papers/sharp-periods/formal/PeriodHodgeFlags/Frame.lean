module

public import PeriodHodgeFlags.Span

@[expose] public section

/-!
# Local projective coordinates of a flag of complex fibers
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeFlags

open AlgebraicBundle HodgeBundles HodgeComparison MixedInverseImage
open scoped AffineRings
variable {S : Schemes.Space} {M : S.left.Modules} (H : Fibers M) (C : Chart M)

structure Frame (r : ℕ) where
  b : ∀ x ∈ Op.locus C.U,Fin r → Fibre M x
  independent : ∀ x h,LinearIndependent ℂ (b x h)
  spans : ∀ x h,span (b x h) = H x

namespace Frame
variable {H C} {r : ℕ} (B : Frame H C r)

def minor (x : Schemes.Point S) (h : x ∈ Op.locus C.U) := plucker (Map.Frame.basis x C.basis h) (B.b x h)

def coordinates (a : RationalEtale.Pt C.ring) := B.minor (Op.point C.U a) (Op.mem _ a)

def DefinableHolomorphic : Prop := HodgeCoordinates.Holomorphic B.coordinates C.t ∧
  HodgeCoordinates.Defined B.coordinates (RationalMorphism.storage C)

theorem proportional (V : Frame H C r) (x : RationalEtale.Pt C.ring) :
    ∃ c : ℂ,c ≠ 0 ∧ V.coordinates x = c • B.coordinates x :=
  change _ _ _ (B.independent ..) (V.independent ..) (by rw [V.spans,B.spans])

theorem invariant (V : Frame H C r) (h : B.DefinableHolomorphic) : V.DefinableHolomorphic := by
  constructor
  · intro x
    obtain ⟨L⟩ := h.1 x
    refine ⟨⟨L.u,L.field,L.analytic,?_⟩⟩
    filter_upwards [L.realizes] with y hy
    obtain ⟨c,hc,he⟩ := B.proportional V (L.u.g y)
    obtain ⟨a,ha,hu⟩ := hy
    exact ⟨c*a,mul_ne_zero hc ha,by rw [he,hu,smul_smul]⟩
  intro f g
  have he : HodgeCoordinates.ratio V.coordinates f g = HodgeCoordinates.ratio B.coordinates f g := by
    funext x
    obtain ⟨c,hc,hv⟩ := B.proportional V x
    simp only [HodgeCoordinates.ratio,hv,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hc]
  rw [he]
  exact h.2 f g

end Frame

/-- The rank and pointwise frames may be chosen separately on
each algebraic chart. Only their projective coordinates matter. -/
def DefinableHolomorphic := ∀ x : Schemes.Point S,∃ (C : Chart M) (r : ℕ) (B : Frame H C r),
  x ∈ Op.locus C.U ∧ B.DefinableHolomorphic

end SharpPeriods.HodgeFlags
