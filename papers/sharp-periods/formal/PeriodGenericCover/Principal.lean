module

public import PeriodGenericCover.Morphisms
public import PeriodAffineDescent

@[expose] public section

/-!
# Locally invertible restrictions on principal affine neighborhoods
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GenericCover

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Reducible Subcover

open scoped Classical

variable {X : Scheme.{0}} {R : Type} [CommRing R] (u : Spec (.of R) ⟶ X)
  (U : X.Opens) (x : R)

abbrev principal := Spec.map (CommRingCat.ofHom (algebraMap R (Loc x)))

def Inside := Set.range (principal x ≫ u) ⊆ U

theorem exists_inside (z : PrimeSpectrum R) (hz : u z ∈ U) :
    ∃ d, Inside u U d ∧ z ∈ PrimeSpectrum.basicOpen d := by
  have ho := U.isOpen.preimage u.continuous
  obtain ⟨_,⟨d,rfl⟩,hd,hs⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hz ho
  refine ⟨d,?_,hd⟩
  rintro _ ⟨y,rfl⟩
  have h : Set.range (principal d) = (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.localization_away_comap_range _ _
  exact hs (h.subset (mem_range_self y))

variable {ι : Type} (C : ι → X.Opens)

structure Basis where
  count : ℕ
  p : Fin count → R
  chart : Fin count → ι
  cover : Ideal.span (Set.range p) = ⊤
  inside : ∀ t, Inside u (C (chart t)) (p t)

theorem basis (hc : ∀ x : PrimeSpectrum R, ∃ i, u x ∈ C i) : Nonempty (Basis u C) := by
  choose t ht using hc
  choose p hp hs using fun x : PrimeSpectrum R => exists_inside u (C (t x)) x (ht x)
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

variable {K S : Type} [Field K] [Algebra K R] [CommRing S] [Algebra K S]
  (r : R →ₐ[K] S)

def localization : Loc x →ₐ[K] Loc (r x) :=
  localLift x ((put K (r x)).comp r) (IsLocalization.Away.algebraMap_isUnit (S := Loc (r x)) (r x))

theorem localization_comp : (localization x r).comp (put K x) = (put K (r x)).comp r :=
  localLift_comp ..

theorem localization_map : spec (localization x r) ≫ principal x = principal (r x) ≫ spec r := by
  change spec (localization x r) ≫ spec (put K x) = spec (put K (r x)) ≫ spec r
  rw [← compose,localization_comp,compose]

theorem pull_inside (h : Inside u U x) : Inside (spec r ≫ u) U (r x) := by
  unfold Inside
  rw [← Category.assoc,← localization_map,Category.assoc]
  rintro _ ⟨z,rfl⟩
  exact h (mem_range_self (spec (localization x r) z))

variable {f : X ⟶ Spec (.of K)} {V : Member X} {i j : Fin 2} {F G : Set X}
  (A : Region f V i F R) (B : Region f V j G S)

/-- The lifted principal chart gives a two-sided local inverse. -/
theorem near (hr : A.Induces B r) (hi : j ≤ i) (hg : Set.range (principal x ≫ A.into) ⊆ G) :
    AffineDescent.Near r x ⊥ ⊥ := by
  obtain ⟨w,hw⟩ := V.arrows hi
  have he : (principal x ≫ A.inc ≫ w) ≫ V.f j = principal x ≫ A.into := by
    rw [Category.assoc,Category.assoc,hw]
    rfl
  obtain ⟨g,hg'⟩ := B.lift _ (he.symm ▸ hg)
  rw [he] at hg'
  have l : g ≫ spec r = principal x := by
    apply (cancel_mono A.into).mp
    rw [Category.assoc,hr,hg']
  have t : spec (localization x r) ≫ g = principal (r x) := by
    apply (cancel_mono B.into).mp
    rw [Category.assoc,hg',← Category.assoc,localization_map,Category.assoc,hr]
  let b := Spec.preimage g
  have a : CommRingCat.ofHom r.toRingHom ≫ b = CommRingCat.ofHom (algebraMap R (Loc x)) := by
    apply Spec.map_injective
    rw [Spec.map_comp,show Spec.map b = g from Spec.map_preimage _]
    exact l
  have c : b ≫ CommRingCat.ofHom (localization x r).toRingHom = CommRingCat.ofHom (algebraMap S (Loc (r x))) := by
    apply Spec.map_injective
    rw [Spec.map_comp,show Spec.map b = g from Spec.map_preimage _]
    exact t
  apply AffineDescent.near_of_inverse r x b.hom (localization x r).toRingHom
  · exact fun z => congrArg (fun w : CommRingCat.of R ⟶ CommRingCat.of (Loc x) => w.hom z) a
  · exact AlgHom.congr_fun (localization_comp x r)
  exact fun z => congrArg (fun w : CommRingCat.of S ⟶ CommRingCat.of (Loc (r x)) => w.hom z) c

end SharpPeriods.GenericCover
