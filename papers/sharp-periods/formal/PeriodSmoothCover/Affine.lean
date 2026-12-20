module

public import PeriodSmoothCover.Strips

@[expose] public section

/-!
# Every finite-type affine complex scheme has a finite smooth cover with compact lifting
-/

noncomputable section

open Set Filter Function MvPolynomial
open scoped Classical Topology SharpPeriods.AffineRings

namespace SharpPeriods.SmoothCover

open AlgebraicChart
variable {A : Type} [CommRing A] [Algebra ℂ A] {n : ℕ} (π : Poly n →ₐ[ℂ] A)
  (hπ : Surjective π) (s : Finset (Poly n)) (hs : Ideal.span (s : Set (Poly n)) = RingHom.ker π.toRingHom)

def Covers (T : Finset (Chart A)) : Prop := ∀ (x : ℕ → Point A) (a : Point A),
  Tendsto x atTop (𝓝 a) → ∃ C ∈ T, C.Lifts x a

include hπ hs in
theorem presentation (h₀ : 0 ∉ s) : ∃ T : Finset (Chart A), Covers T := by
  have hn : product s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a ha e => h₀ (e ▸ ha)
  obtain ⟨K,hK⟩ := Alteration.global_alteration hn
  let I := K × Finset (Fin n)
  choose T h using fun i : I => strip π hπ s hs i.1.val i.2
  refine ⟨Finset.univ.biUnion T,fun x a hx => ?_⟩
  have hv : Tendsto (fun i => vector π (x i)) atTop (𝓝 (vector π a)) :=
    tendsto_pi_nhds.mpr fun j => lim_iff.mp hx (π (X j))
  obtain ⟨C,hC,y,p,φ,hφ,hy,hp,he⟩ := hK.sequences hv.isCompact_insert_range
    (fun i => mem_insert_of_mem _ (mem_range_self i))
  have ep : evaluate C.π p = vector π a := by
    apply tendsto_nhds_unique ((evaluate_analytic C.π p).continuousAt.tendsto.comp hy)
    exact (hv.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun i => (he i).2.symm)
  have hh : ∃ᶠ i in atTop, ∃ J, support (C.V.u (y i)) = J :=
    (Eventually.of_forall fun _ => ⟨_,rfl⟩).frequently
  obtain ⟨J,hJ⟩ := frequently_exists.mp hh
  obtain ⟨ψ,hψ,eq⟩ := extraction_of_frequently_atTop hJ
  let j : I := (⟨C,hC⟩,J)
  obtain ⟨L,hL,hl⟩ := h j (x ∘ (φ ∘ ψ)) a (y ∘ ψ) p (hy.comp hψ.tendsto_atTop) hp ep
    (fun i => ⟨(he _).1,(he _).2,eq i⟩)
  exact ⟨L,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hL⟩,hl.subseq (hφ.comp hψ)⟩

/-- No smoothness, irreducibility or reducedness of A is required. -/
theorem affine (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] :
    ∃ T : Finset (Chart A), Covers T := by
  obtain ⟨n,π,hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType ℂ A)
  obtain ⟨s,h₀,hs⟩ := generators (RingHom.ker π.toRingHom)
  exact presentation π hπ s hs h₀

end SharpPeriods.SmoothCover
