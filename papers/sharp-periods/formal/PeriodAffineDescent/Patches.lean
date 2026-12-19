module

public import PeriodSubcover.Quotient
public import PeriodEmbeddings.CohomologyMap

@[expose] public section

/-! # Localization of a finite algebra diagram at global sections -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings SharpPeriods.Subcover
open scoped Classical
namespace SharpPeriods.AffineDescent

variable {l : ℕ} {K : Type} [CommRing K] (A : Covering l K)

structure Patches (ι : Type) where
  val : ∀ i, ι → A.ring i
  comm : ∀ i j (h : Le i j) a, A.restrict i j h (val i a) = val j a

namespace Patches

variable {A} {ι : Type} (P : Patches A ι) (S : Finset ι)
    (i j t : Index l)

def Covers := ∀ i, Ideal.span (range (P.val i)) ⊔ A.ideal i = ⊤

abbrev product := Koszul.prodAt (P.val i) S

theorem restrict (h : Le i j) : A.restrict i j h (P.product S i) = P.product S j := by
  simp only [product,Koszul.prodAt,map_prod,P.comm]

abbrev invert := Loc (P.product S i)

abbrev includeRing := put K (P.product S i)

theorem invertible (h : Le i j) : IsUnit (((P.includeRing S j).comp (A.restrict i j h)) (P.product S i)) := by
  rw [AlgHom.comp_apply,P.restrict]
  exact IsLocalization.Away.algebraMap_isUnit _

def arrow (h : Le i j) : P.invert S i →ₐ[K] P.invert S j :=
  localLift _ _ (P.invertible S i j h)

theorem comm_arrow (h : Le i j) : (P.arrow S i j h).comp (P.includeRing S i) =
    (P.includeRing S j).comp (A.restrict i j h) := localLift_comp _ _ _

theorem arrow_id : P.arrow S i i le_rfl = AlgHom.id K (P.invert S i) := by
  apply local_ext (P.product S i)
  change (P.arrow S i i le_rfl).comp (P.includeRing S i) = _
  rw [comm_arrow,A.id,AlgHom.comp_id,AlgHom.id_comp]

theorem arrow_chain (h : Le i j) (e : Le j t) :
    (P.arrow S j t e).comp (P.arrow S i j h) = P.arrow S i t (le_trans h e) := by
  apply local_ext (P.product S i)
  change ((P.arrow S j t e).comp (P.arrow S i j h)).comp (P.includeRing S i) =
    (P.arrow S i t _).comp (P.includeRing S i)
  rw [AlgHom.comp_assoc,comm_arrow,← AlgHom.comp_assoc,comm_arrow,AlgHom.comp_assoc,A.comp,comm_arrow]

abbrev localIdeal := (A.ideal i).map (P.includeRing S i)

theorem along (h : Le i j) : P.localIdeal S i ≤ (P.localIdeal S j).comap (P.arrow S i j h) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change ((P.arrow S i j h).comp (P.includeRing S i)) x ∈ P.localIdeal S j
  rw [comm_arrow]
  exact Ideal.mem_map_of_mem _ (A.along i j h hx)

abbrev localize : Covering l K where
  ring := P.invert S
  ideal := P.localIdeal S
  restrict := P.arrow S
  comp := P.arrow_chain S
  id := P.arrow_id S
  along := P.along S

def into : Hom A (P.localize S) where
  map := P.includeRing S
  comm := P.comm_arrow S
  along _ := Ideal.le_comap_map

theorem sections : Localization.Sections ((P.into S).map i) (Submonoid.powers (P.product S i))
    (A.ideal i) ((P.localize S).ideal i) := ⟨put_local _,rfl⟩

instance [∀ i, Algebra.FiniteType K (A.ring i)] : ∀ i, Algebra.FiniteType K ((P.localize S).ring i) :=
  fun i => loc_finite (P.product S i)

instance [∀ i, Algebra.FormallySmooth K (A.ring i)] : ∀ i, Algebra.FormallySmooth K ((P.localize S).ring i) :=
  fun i => loc_smooth (P.product S i)

instance [∀ i, Algebra ℂ (A.ring i)] : ∀ i, Algebra ℂ ((P.localize S).ring i) :=
  fun i => inferInstanceAs <| Algebra ℂ (Loc (P.product S i))

instance [Algebra ℂ K] [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)] :
    ∀ i, IsScalarTower ℂ K ((P.localize S).ring i) :=
  fun i => inferInstanceAs <| IsScalarTower ℂ K (Loc (P.product S i))

end Patches
end SharpPeriods.AffineDescent


end

/-! # The augmented diagram of localizations -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings SharpPeriods.Subcover
open scoped Classical
namespace SharpPeriods.AffineDescent.Patches

variable {l : ℕ} {K : Type} [CommRing K] {A : Covering l K}
    {ι : Type} [LinearOrder ι] (P : Patches A ι) {S T : Finset ι} (h : S ⊆ T)

def increase (i : Index l) : P.invert S i →ₐ[K] P.invert T i := enlarge K (Koszul.prod_sub (P.val i) h)

theorem increase_eq (i : Index l) : (P.increase h i).comp (P.includeRing S i) = P.includeRing T i := enlarge_comp _ _

def deepen : Hom (P.localize S) (P.localize T) where
  map := P.increase h
  along i := enlarge_along K (Koszul.prod_sub (P.val i) h) (A.ideal i)
  comm i j e := by
    apply local_ext (P.product S i)
    change ((P.arrow T i j e).comp (P.increase h i)).comp (P.includeRing S i) =
      ((P.increase h j).comp (P.arrow S i j e)).comp (P.includeRing S i)
    rw [AlgHom.comp_assoc,AlgHom.comp_assoc,increase_eq,comm_arrow,comm_arrow,← AlgHom.comp_assoc,increase_eq]

variable [Algebra ℂ K] (i : Index l) (n : ℕ)

theorem edge (w : Koszul.Formal (A.ideal i) (DeRham.Omega K (A.ring i) n) (P.val i)) :
    (P.deepen h).cell n i ((P.sections S i).complete n (w S)) =
      (P.sections T i).complete n (AdicCompletion.map (A.ideal i)
        (Koszul.Away.restrict _ (Koszul.prod_sub (P.val i) h)) (w S)) :=
  Localization.Sections.restrict n _ ((P.deepen h).along i) (P.increase_eq h i)
    (P.sections S i) (P.sections T i) (Koszul.prod_sub _ h) (w S)

end SharpPeriods.AffineDescent.Patches


end

/-! # Compatible localization of a smooth presentation -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings SharpPeriods.Subcover
open scoped Classical
namespace SharpPeriods.AffineDescent.Patches

variable {l : ℕ} {K : Type} [CommRing K] {A B : Covering l K}
    {ι : Type} (P : Patches A ι) (f : Hom A B) (S : Finset ι) (i : Index l)

theorem closed_empty : (P.into ∅).Closed := by
  intro i
  constructor
  · intro z
    obtain ⟨n,a,he⟩ := IsLocalization.Away.surj (P.product ∅ i) z
    change z * P.includeRing ∅ i (P.product ∅ i)^n = P.includeRing ∅ i a at he
    refine ⟨a,?_⟩
    have hm : P.includeRing ∅ i (P.product ∅ i) = 1 :=
      (congrArg (P.includeRing ∅ i) (show P.product ∅ i = 1 from Finset.prod_empty)).trans (map_one _)
    rw [hm,one_pow,mul_one] at he
    exact he.symm
  ext a
  change a ∈ A.ideal i ↔ (P.into ∅).map i a ∈ (P.localize ∅).ideal i
  rw [mem_extended _ (P.sections ∅ i)]
  simp [product,Koszul.prodAt]

def image : Patches B ι where
  val i a := f.map i (P.val i a)
  comm i j h a := by
    change ((B.restrict i j h).comp (f.map i)) (P.val i a) = _
    rw [f.comm,AlgHom.comp_apply,P.comm]

theorem image_prod : f.map i (P.product S i) = (P.image f).product S i := map_prod _ _ _

theorem maps :
    Localization.Sections (((P.image f).into S).map i) (Submonoid.powers (f.map i (P.product S i)))
      (B.ideal i) (((P.image f).localize S).ideal i) := by
  rw [image_prod]
  exact (P.image f).sections S i

def lifted : P.invert S i →ₐ[K] (P.image f).invert S i :=
  Subcover.extend (f.map i) _ (P.maps f S i)

theorem lifted_comp : (P.lifted f S i).comp (P.includeRing S i) = ((P.image f).includeRing S i).comp (f.map i) :=
  extend_comp _ _ _

def map : Hom (P.localize S) ((P.image f).localize S) where
  map := P.lifted f S
  along i := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change ((P.lifted f S i).comp (P.includeRing S i)) x ∈ (P.image f).localIdeal S i
    rw [lifted_comp]
    exact Ideal.mem_map_of_mem _ (f.along i hx)
  comm i j h := by
    apply local_ext (P.product S i)
    let Q := P.image f
    change ((Q.arrow S i j h).comp (P.lifted f S i)).comp (P.includeRing S i) =
      ((P.lifted f S j).comp (P.arrow S i j h)).comp (P.includeRing S i)
    dsimp only [Q]
    rw [AlgHom.comp_assoc,lifted_comp,← AlgHom.comp_assoc,comm_arrow,AlgHom.comp_assoc,f.comm]
    conv_rhs => rw [AlgHom.comp_assoc,comm_arrow,← AlgHom.comp_assoc,lifted_comp,AlgHom.comp_assoc]

theorem map_closed (h : f.Closed) : (P.map f S).Closed := by
  intro i
  refine ⟨extend_onto _ _ (P.maps f S i) (h i).1,?_⟩
  change (A.ideal i).map (P.includeRing S i) = _
  rw [(h i).2]
  exact extend_ideal _ _ (P.maps f S i)

end SharpPeriods.AffineDescent.Patches
