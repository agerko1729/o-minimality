module

public import PeriodHodgeFlags.Frame

@[expose] public section

/-!
# Principal neighborhoods carrying regular Grassmannian coordinates
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeFlags

open AlgebraicBundle HodgeBundles HodgeComparison MixedInverseImage
open scoped AffineRings
variable {S : Schemes.Space} {M : S.left.Modules} {H : Fibers M} {C : Chart M} {r : ℕ}
variable (B : Frame H C r) {x : Schemes.Point S}

abbrev Indices (C : Chart M) (r : ℕ) := Fin r → Fin C.r

structure Column where
  pivot : Indices C r
  injective : Function.Injective pivot
  val : Indices C r → C.ring
  proportional : ∀ x (h : x ∈ Op.locus C.U),HodgeCoordinates.Collinear
    (MixedStalks.scalar x h ∘ val) (B.minor x h)

namespace Column
variable {B} (b : Column B)

abbrev denom := b.val b.pivot
abbrev U := Op.basic C.U b.denom
abbrev below : b.U ≤ C.U := Op.basic_le ..
abbrev inside (h : x ∈ Op.locus b.U) : x ∈ Op.locus C.U := b.below h

theorem valid (hx : x ∈ Op.locus b.U) : B.minor x (b.inside hx) b.pivot ≠ 0 := by
  have h := b.inside hx
  have hn := (MixedStalks.basic x h b.denom).mp hx
  obtain ⟨f,hf⟩ := HodgeFlags.pivot (Map.Frame.basis x C.basis h) (B.b x h) (B.independent x h)
  have he := b.proportional x h b.pivot f
  exact right_ne_zero_of_mul (he ▸ mul_ne_zero hn hf)

end Column

theorem column [Smooth S.hom] (h : B.DefinableHolomorphic) (hx : x ∈ Op.locus C.U) :
    ∃ b : Column B,x ∈ Op.locus b.U := by
  obtain ⟨f,hf⟩ := pivot (Map.Frame.basis x C.basis hx) (B.b x hx) (B.independent x hx)
  have hv (y : Schemes.Point S) (hy : y ∈ Op.locus C.U) :
      B.coordinates (Op.char C.U hy) = B.minor y hy := by
    have he (z) (hz : z ∈ Op.locus C.U) (he : z = y) : B.minor z hz = B.minor y hy := by subst z; rfl
    exact he _ _ (Op.point_char _ hy)
  have ht (y : Schemes.Point S) (hy : y ∈ Op.locus C.U) (v : C.ring) :
      MixedStalks.scalar y hy v = Op.char C.U hy v :=
    (Stalk.char_germ y C.U hy v).trans (Op.value_eq ..)
  obtain ⟨a,ha,he⟩ := HodgeCoordinates.regular _ C.coordinates h.2 h.1
    (Op.char C.U hx) f (by rw [hv]; exact hf)
  have hg (y : Schemes.Point S) (hy : y ∈ Op.locus C.U) :
      HodgeCoordinates.Collinear (MixedStalks.scalar y hy ∘ a) (B.minor y hy) := by
    rw [show MixedStalks.scalar y hy ∘ a = (Op.char C.U hy) ∘ a from funext fun _ => ht y hy _,← hv]
    exact he _
  exact ⟨⟨f,indices _ _ hf,a,hg⟩,(MixedStalks.basic x hx _).mpr (by rwa [ht])⟩

end SharpPeriods.HodgeFlags
