module

public import PeriodPureCharts
public import PeriodPureOne
public import PeriodPureRiemann

@[expose] public section

/-! # Relative dimension from a free module of Kähler differentials -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PurePolar
open AlgebraicBundleSheet AlgebraicBundleLine Schemes
open scoped AffineRings Schemes
variable {X:Space} {R S J:Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] [Fintype J]

omit [Algebra ℂ R] in
theorem nonempty_span {s:Set R} (hs:Ideal.span s=⊤) :
    Ideal.span {d|d∈s ∧ Nontrivial (Away d)}=⊤ := by
  by_contra e
  obtain ⟨I,hI,f⟩:=Ideal.exists_le_maximal _ e
  apply hI.ne_top
  apply top_unique
  rw [←hs,Ideal.span_le]
  intro d hd
  rcases subsingleton_or_nontrivial (Away d) with h | h
  · have t:= (IsLocalization.subsingleton_iff (M:=Submonoid.powers d)).mp h
    obtain ⟨n,hn⟩:=(Submonoid.mem_powers_iff 0 d).mp t
    exact hI.isPrime.mem_of_pow_mem n (by rw [hn];exact I.zero_mem)
  exact f (Ideal.subset_span ⟨hd,h⟩)

theorem smooth_free [Algebra.Smooth ℂ R] (b:Module.Basis J R (KaehlerDifferential ℂ R)) :
    SmoothOfRelativeDimension (Fintype.card J) (affine R).hom := by
  obtain ⟨s,hs,h⟩:=Algebra.Smooth.exists_span_eq_top_isStandardSmooth ℂ R
  refine (HasRingHomProperty.Spec_iff (P:=@SmoothOfRelativeDimension _) (φ:=CommRingCat.ofHom (algebraMap ℂ R))).mpr
    ⟨_,nonempty_span hs,?_⟩
  intro d hd
  have := h d hd.1
  have := hd.2
  change RingHom.IsStandardSmoothOfRelativeDimension _ ((algebraMap R (Away d)).comp (algebraMap ℂ R))
  rw [←IsScalarTower.algebraMap_eq,RingHom.isStandardSmoothOfRelativeDimension_algebraMap,
    Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth]
  have:=KaehlerDifferential.isLocalizedModule_map ℂ R (Away d) (Submonoid.powers d)
  let c:=Module.Basis.ofIsLocalizedModule (Away d) (Submonoid.powers d)
    (KaehlerDifferential.map ℂ ℂ R (Away d)) b
  have:=Module.Finite.of_basis c
  rw [←Module.finrank_eq_rank,Module.finrank_eq_card_basis c]

theorem one [Algebra.Smooth ℂ R] (b:PureCurve.Generator ℂ R) : SmoothOfRelativeDimension 1 (affine R).hom := by
  let c:Module.Basis (Fin 1) R (KaehlerDifferential ℂ R):=
    (Module.Basis.singleton (Fin 1) R).map (b.coeff.symm.trans (PureCurve.differentials ℂ R))
  simpa only [Fintype.card_fin] using smooth_free c

theorem two {g:ℕ} (H:PureHyperelliptic.Data g) (A:PureAtlas.Two X H.u H.v) :
    SmoothOfRelativeDimension 1 X.hom := by
  have : ∀i,IsAffine ((PureHyperScheme.opens A).X i) :=
    fun _ => inferInstanceAs (IsAffine (Spec (.of H.R)))
  refine HasRingHomProperty.of_source_openCover (P:=@SmoothOfRelativeDimension 1)
    (PureHyperScheme.opens A) fun b => ?_
  apply (HasRingHomProperty.iff_of_isAffine (P:=@SmoothOfRelativeDimension 1)).mp
  change SmoothOfRelativeDimension 1 ((PureHyperScheme.side A b).left ≫ X.hom)
  rw [Over.w]
  exact one H.B

end SharpPeriods.PurePolar
