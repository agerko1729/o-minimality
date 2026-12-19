module

public import PeriodSchemes.Algebras
public import PeriodSubcover.Quotient

@[expose] public section

/-! # Principal opens subordinate to a finite affine cover -/

noncomputable section
set_option autoImplicit false
open Set Function CategoryTheory
open SharpPeriods.Schemes
open scoped Classical
namespace SharpPeriods.CoverIndependence

variable {X : Space} {ι : Type} {R : Type} [CommRing R] [Algebra ℂ R]
    (C : ι → Chart X) (u : affine R ⟶ X)

structure Basis where
  count : ℕ
  p : Fin count → R
  chart : Fin count → ι
  cover : Ideal.span (Set.range p) = ⊤
  inside : ∀ t, Inside u (C (chart t)).enter (p t)

theorem basis (hc : ∀ y : X.left, ∃ i, y ∈ (C i).support) : Nonempty (Basis C u) := by
  choose t ht using fun x : PrimeSpectrum R => hc (u.left x)
  choose p hp hs using fun x : PrimeSpectrum R => exists_inside u (C (t x)).enter x (ht x)
  let D (x : PrimeSpectrum R) : Set (PrimeSpectrum R) := PrimeSpectrum.basicOpen (p x)
  have ho (x) : IsOpen (D x) := (PrimeSpectrum.basicOpen (p x)).isOpen
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover D ho (fun x _ => mem_iUnion.mpr ⟨x,hs x⟩)
  let e := Fintype.equivFin S
  let q (i) := p (e.symm i).val
  have hh (x : PrimeSpectrum R) : ∃ i, q i ∉ x.asIdeal := by
    obtain ⟨y,hy,hx⟩ := mem_iUnion₂.mp (hS (mem_univ x))
    exact ⟨e ⟨y,hy⟩,by simpa only [q,Equiv.symm_apply_apply] using (show p y ∉ x.asIdeal from hx)⟩
  have he : Ideal.span (Set.range q) = ⊤ := by
    by_contra hn
    obtain ⟨I,hI,hsub⟩ := (Ideal.span (Set.range q)).exists_le_maximal hn
    obtain ⟨i,hi⟩ := hh ⟨I,hI.isPrime⟩
    exact hi (hsub (Ideal.subset_span (mem_range_self i)))
  exact ⟨⟨_,q,fun i => t (e.symm i).val,he,fun i => hp (e.symm i).val⟩⟩

end SharpPeriods.CoverIndependence


end

/-! # Pulling a principal open through an affine morphism -/

noncomputable section
set_option autoImplicit false
open Set Function CategoryTheory SharpPeriods.Schemes
open scoped Classical
namespace SharpPeriods.CoverIndependence

variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (d : R)

def localization : Away d →ₐ[ℂ] Away (f d) :=
  Subcover.localLift d ((localize (f d)).comp f) (IsLocalization.Away.algebraMap_isUnit (S:=Away (f d)) (f d))

theorem localization_comp : (localization f d).comp (localize d) = (localize (f d)).comp f :=
  Subcover.localLift_comp ..

theorem localization_map : specMap (localization f d) ≫ principal d = principal (f d) ≫ specMap f := by
  unfold principal
  rw [← spec_comp,localization_comp,spec_comp]

theorem take_inside {X Y : Space} (u : affine R ⟶ X) (g : Y ⟶ X) (h : Inside u g d) :
    Inside (specMap f ≫ u) g (f d) := by
  unfold Inside
  rw [← Category.assoc,← localization_map,Category.assoc]
  rintro _ ⟨x,rfl⟩
  exact h (mem_range_self ((specMap (localization f d)).left x))

variable {X Y : Space} {l : ℕ} {C : Cover X l} {b : Y ⟶ X}
    (T : Regions C b) {i j : Cech.Index l} (h : Cech.setAt i ⊆ Cech.setAt j)
    (x : (T i).ring) (v : affine (Away x) ⟶ affine (T j).ring)
    (hv : v ≫ (T j).into = principal x ≫ (T i).into)

include hv in
theorem inverse_left : (algebraMapOf v).comp (T.restriction i j h) = localize x := by
  apply spec_inj
  rw [spec_comp,Regions.restriction,spec_recover,spec_recover]
  apply T.inject
  rw [Category.assoc,T.arrow_fac,hv]
  rfl

include hv in
theorem inverse_right : (localization (T.restriction i j h) x).comp (algebraMapOf v) =
    localize (T.restriction i j h x) := by
  apply spec_inj
  rw [spec_comp,spec_recover]
  apply T.inject
  rw [Category.assoc,hv,← Category.assoc,localization_map,Category.assoc,
    show specMap (T.restriction i j h) = T.arrow i j h from spec_recover _,T.arrow_fac]
  rfl

end SharpPeriods.CoverIndependence
