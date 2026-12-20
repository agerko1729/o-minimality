module

public import PeriodSmoothCover.Charts

@[expose] public section

/-!
# Finite smooth charts over an arbitrary affine presentation
-/

noncomputable section

open Set Filter Function MvPolynomial
open scoped Classical Topology SharpPeriods.AffineRings

namespace SharpPeriods.SmoothCover

variable {A B E : Type} [CommRing A] [CommRing B] [CommRing E]
  [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ E]

variable (π : A →ₐ[ℂ] B) (hπ : Surjective π) (s : Finset A) (hs : Ideal.span (s : Set A) = RingHom.ker π.toRingHom)
  [Algebra.Smooth ℂ E] (f : A →ₐ[ℂ] E)

include hs hπ in
theorem principal_opens : ∃ T : Finset (Chart B), ∀ (x : ℕ → Point B) (a : Point B)
    (y : ℕ → Point E) (b : Point E), Tendsto y atTop (𝓝 b) →
    b.comp f = a.comp π → (∀ i, (y i).comp f = (x i).comp π) →
    (∀ r ∈ s, ∃ c, b c ≠ 0 ∧ c * f r = 0) → ∃ C ∈ T, C.Lifts x a := by
  have := Algebra.FiniteType.isNoetherianRing ℂ E
  obtain ⟨t,_,ht⟩ := generators (annihilator s f)
  have ker (r : t) : RingHom.ker π.toRingHom ≤ RingHom.ker ((away r.val).comp f).toRingHom := by
    rw [← hs]
    exact kill (ht ▸ Ideal.subset_span r.property)
  have (r : t) : Algebra.Smooth ℂ (Localization.Away r.val) := SpecializationEtale.Frame.smooth _ (away_etale _)
  let u : t → Chart B := fun r => ⟨_,π.liftOfSurjective hπ _ (ker r)⟩
  refine ⟨Finset.univ.image u,fun x a y b hy hb he h => ?_⟩
  obtain ⟨c,hc,hb'⟩ := nonzero_generator t ht b h
  let r : t := ⟨c,hc⟩
  have e (d : Point E) (hd : d c ≠ 0) (p : Point B) (hp : d.comp f = p.comp π) :
      (lift c d hd).comp (u r).map = p := by
    have h : ((lift c d hd).comp (u r).map).comp π = p.comp π := by
      rw [AlgHom.comp_assoc,show (u r).map.comp π = (away c).comp f from
        AlgHom.liftOfSurjective_comp π hπ _ (ker r),← AlgHom.comp_assoc,lift_map,hp]
    apply AlgHom.ext; intro z
    obtain ⟨v,rfl⟩ := hπ z
    exact DFunLike.congr_fun h v
  obtain ⟨φ,hφ,hn⟩ := extraction_of_eventually_atTop ((lim_iff.mp hy c).eventually_ne hb')
  refine ⟨u r,Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩,
    φ,fun i => lift c (y (φ i)) (hn i),lift c b hb',hφ,?_,e b hb' a hb,fun i => e _ _ _ (he _)⟩
  apply lim_away c
  simpa only [lift_map,comp_def] using hy.comp hφ.tendsto_atTop

end SharpPeriods.SmoothCover
