module

public import PeriodPureCharts.Framed

@[expose] public section

/-! # Algebraic sheets on smooth curves -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureCharts
open AlgebraicBundleSheet AlgebraicBundleLine Schemes
open scoped AffineRings Schemes
variable {X:Space} {R S J:Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] [Fintype J]

def FramedAt (x:Character R) := ∃d:R,x d≠0 ∧
  ∃ (J:Type) (_:Fintype J) (_:Unique J),Nonempty (Sheet ℂ (Away d) J)

theorem unique (D:Sheet ℂ R J) [Nontrivial R]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ R] : Nonempty (Unique J) := by
  have h:=D.frame.basis.finrank_eq
  rw [Module.finrank_pi] at h
  change Cardinal.toNat (Module.rank R (KaehlerDifferential ℂ R))=Fintype.card J at h
  rw [Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 1,Cardinal.toNat_natCast] at h
  obtain ⟨j,hj⟩:=Fintype.card_eq_one_iff.mp h.symm
  exact ⟨⟨⟨j⟩,hj⟩⟩

theorem framed [SmoothOfRelativeDimension 1 (affine R).hom] (x:Character R) : FramedAt x := by
  obtain ⟨s,hs,h⟩:=(HasRingHomProperty.Spec_iff (P:=@SmoothOfRelativeDimension 1)
    (φ:=CommRingCat.ofHom (algebraMap ℂ R))).mp (inferInstanceAs (SmoothOfRelativeDimension 1 (affine R).hom))
  obtain ⟨d,hd,e⟩:∃d∈s,x d≠0:=by
    by_contra! n
    have k:Ideal.span s≤RingHom.ker x.toRingHom:=Ideal.span_le.mpr n
    rw [hs] at k
    have p:x 1=0:=k Submodule.mem_top
    simp at p
  have : Nontrivial (Away d) := (Schemes.extend d ⟨x,e⟩).toRingHom.domain_nontrivial
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ (Away d) := by
    apply (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mp
    rw [IsScalarTower.algebraMap_eq ℂ R]
    exact h d hd
  have:=Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R:=ℂ) (S:=Away d) 1
  obtain ⟨J,_,⟨D⟩⟩:=SmoothDescent.standard ℂ (Away d)
  exact ⟨d,e,J,inferInstance,(unique D).some,⟨D⟩⟩

theorem relative (u:affine R⟶X) [IsOpenImmersion u.left] [SmoothOfRelativeDimension 1 X.hom] :
    SmoothOfRelativeDimension 1 (affine R).hom := by
  rw [←u.w]
  exact inferInstanceAs (SmoothOfRelativeDimension (0+1) (u.left ≫ X.hom))

theorem direct (u:affine R⟶X) (d:R) [IsOpenImmersion u.left] :
    IsOpenImmersion (principal d ≫ u).left :=
  inferInstanceAs (IsOpenImmersion ((principal d).left ≫ u.left))

theorem enters (u:affine R⟶X) (d:R) (y:window d) :
    applyAt (principal d ≫ u) (Schemes.extend d y)=applyAt u y.val := by
  rw [applyAt,←Category.assoc,principal_fac];rfl

end SharpPeriods.PureCharts
