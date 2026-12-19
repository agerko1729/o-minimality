module

public import PeriodSubcover.Corners
public import PeriodAffineDescent.Augment
public import PeriodSubcover.Quotient

@[expose] public section

/-! # Duplicating a chart that contains the locus -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Leray SharpPeriods.Subcover
open scoped Classical
namespace SharpPeriods.AffineDescent

variable {l : ℕ} (a : Vertex l) (i j : Index l) (V : Finset (Vertex l))

def addVertex := index (insert a (setAt i)) (by
  obtain ⟨b,hb,hc⟩ := active i
  exact ⟨b,Finset.mem_insert_of_mem hb,hc⟩)

@[simp] theorem set_addVertex : setAt (addVertex a i) = insert a (setAt i) := setAt_index _ _

theorem add_mono (h : Le i j) : Le (addVertex a i) (addVertex a j) := by
  rw [Le,set_addVertex,set_addVertex]
  exact Finset.insert_subset_insert a h

theorem add_le : Le i (addVertex a i) := by
  rw [Le,set_addVertex]
  exact Finset.subset_insert _ _

theorem outside_add (h : a ∈ V) : outside V (addVertex a i) = outside V i := by
  ext x
  simp only [outside,set_addVertex,Finset.mem_sdiff,Finset.mem_insert]
  constructor
  · exact fun ⟨hx,hn⟩ => ⟨hx.resolve_left (fun he => hn (he.symm ▸ h)),hn⟩
  exact fun ⟨hx,hn⟩ => ⟨Or.inr hx,hn⟩

theorem fixed (S : Keys {a}) : addVertex a (node {a} i S) = addVertex a i := by
  apply setAt_injective
  rw [set_addVertex,set_node,set_addVertex]
  apply le_antisymm
  · refine Finset.insert_subset (Finset.mem_insert_self ..) (Finset.union_subset (Finset.subset_insert ..) ?_)
    rintro b hb
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp c.2))
  exact Finset.insert_subset_insert _ Finset.subset_union_left

def adding : Retraction (∅ : Set (Index l)) ∅ where
  index := addVertex a
  mono := add_mono a _ _
  fixes _ h _ := h.elim

variable {K : Type} [CommRing K] (A : Covering l K)

def adjoin : Hom A ((adding a).pull A) where
  map i := A.restrict i _ (add_le a i)
  comm i j h := (A.comp _ _ _ (add_le a i) (add_mono a i j h)).trans (A.comp _ _ _ h (add_le a j)).symm
  along i := A.along _ _ (add_le a i)

theorem trivial_section (h : Le i j) (he : i = j) :
    Localization.Sections (A.restrict i j h) (Submonoid.powers 1) (A.ideal i) (A.ideal j) := by
  subst j
  rw [A.id]
  constructor
  · have hm : Localization.action (AlgHom.id K (A.ring i)) = Algebra.id (A.ring i) :=
      Algebra.algebra_ext _ _ (fun _ => rfl)
    unfold Localization.Localizes
    rw [hm,Submonoid.powers_one]
    exact IsLocalization.self bot_le
  exact Ideal.map_id _

def repeated : Principal ((adding a).pull A) {a} i where
  p _ := 1
  cover := (Ideal.eq_top_iff_one _).mpr (Submodule.mem_sup_left
    (Ideal.subset_span (mem_range_self (⟨a,Finset.mem_singleton_self a⟩ : ↥({a} : Finset _)))))
  localize S := by
    rw [Koszul.prodAt,Finset.prod_const_one]
    exact trivial_section _ _ A _ (fixed a i S).symm

end SharpPeriods.AffineDescent


end

/-! # Descent when each principal intersection is contained in some chart -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Leray SharpPeriods.Subcover
open scoped Classical
namespace SharpPeriods.AffineDescent

variable {l : ℕ} {V : Finset (Vertex l)} (r : Index l) (a : Vertex l) (h : a ∈ V)

include h in
theorem splits_one : Splits {a} (overSet V r) := by
  intro i hi
  have he : setAt r ⊆ outside {a} i := by
    intro b hb
    obtain ⟨hg,hv⟩ := Finset.mem_sdiff.mp (hi hb)
    exact Finset.mem_sdiff.mpr ⟨hg,fun ha => hv ((Finset.mem_singleton.mp ha).symm ▸ h)⟩
  obtain ⟨t,ht,hn⟩ := active r
  let j := index _ ⟨t,he ht,hn⟩
  have hj : setAt j = outside {a} i := setAt_index _ _
  exact ⟨j,fun b hb => Finset.mem_sdiff.mpr ⟨hj.symm ▸ he hb,(Finset.mem_sdiff.mp (hi hb)).2⟩,hj.symm⟩

variable {K : Type} [CommRing K] [Algebra ℂ K] {A B : Covering l K} {U : Set (Index l)}
    (g : Upper U) (hs : Splits {a} U)

include g hs in
theorem repeated_acyclic : Acyclic ((adding a).pull B) U := by
  have hc : PrincipalCorners ((adding a).pull B) {a} U := fun i _ _ => ⟨repeated a i B⟩
  exact (hc.exact.rows hs g).acyclic g

variable [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]
    [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)] [∀ i, Algebra.FormallySmooth K (B.ring i)]
    (p : Hom B A) (hp : p.Closed)

include g hs hp in
theorem duplicated (e : (adjoin a A).Closed) : Acyclic B U := by
  apply (Subcover.independent g ((adjoin a A).comp p) (Hom.closed_comp hp e)
    ((adding a).map p) ((adding a).closed p hp)).mpr
  exact repeated_acyclic a g hs

variable {ι : Type} [LinearOrder ι] [Fintype ι] (P : Patches B ι) (hc : P.Covers)

include hp hc g in
theorem principal_trivializations
    (h : ∀ S ≠ ∅, ∃ a, Splits {a} U ∧ (adjoin a ((P.image p).localize S)).Closed) : Acyclic B U := by
  have he : P.Local U := by
    intro S hS
    obtain ⟨a,h₁,h₂⟩ := h S hS
    exact duplicated a g h₁ (P.map p S) (P.map_closed p S hp) h₂
  exact Patches.descent he hc g

end SharpPeriods.AffineDescent


end

/-! # Surjectivity and equality of ideals after inverting one element -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Subcover
open scoped Classical
namespace SharpPeriods.AffineDescent

variable {K R T : Type} [CommRing K] [CommRing R] [CommRing T] [Algebra K R] [Algebra K T]
    (f : R →ₐ[K] T) (x : R) (I : Ideal R) (J : Ideal T)

structure Near : Prop where
  onto : ∀ b : T, ∃ (n : ℕ) (a : R), (f x)^n * b = f a
  along : ∀ a : R, f a ∈ J → ∃ n : ℕ, x^n * a ∈ I

namespace Near

variable {f x I J} (h : Near f x I J)

include h in
theorem grows {y : R} (e : x ∣ y) : Near f y I J := by
  obtain ⟨v,hv⟩ := e
  rw [hv,mul_comm]
  constructor
  · intro b
    obtain ⟨n,a,ha⟩ := h.onto b
    exact ⟨n,v^n*a,by rw [map_mul,mul_pow,mul_assoc,ha,map_mul,map_pow]⟩
  intro a ha
  obtain ⟨n,hn⟩ := h.along a ha
  exact ⟨n,by rw [mul_pow,mul_assoc];exact I.mul_mem_left _ hn⟩

include h in
theorem covers : Near f x ⊤ ⊤ := ⟨h.onto,fun _ _ => ⟨0,Submodule.mem_top⟩⟩

variable {y : T} (hy : f x = y) (g : Loc x →ₐ[K] Loc y) (hg : g.comp (put K x) = (put K y).comp f)

include hg in
theorem put_apply (a : R) : g (put K x a) = put K y (f a) := DFunLike.congr_fun hg a

include h hy hg in
theorem surj : Surjective g := by
  intro z
  obtain ⟨m,b,hb⟩ := IsLocalization.Away.surj y z
  change z * put K y y ^ m = put K y b at hb
  obtain ⟨n,a,ha⟩ := h.onto b
  have hu : IsUnit (put K x x ^ (n+m)) := (IsLocalization.Away.algebraMap_isUnit (S:=Loc x) x).pow _
  have ht : IsUnit (put K y y ^ (n+m)) := (IsLocalization.Away.algebraMap_isUnit (S:=Loc y) y).pow _
  obtain ⟨v,hv⟩ := hu.dvd (a:=put K x a)
  refine ⟨v,ht.mul_left_cancel ?_⟩
  have he := congrArg g hv
  rw [map_mul,map_pow,put_apply g hg,put_apply g hg,hy] at he
  rw [← he,← ha,hy,map_mul,map_pow,pow_add,mul_assoc,mul_comm (put K y y ^ m),hb]

include h hy hg in
theorem ideal (hf : I ≤ J.comap f) : I.map (put K x) = (J.map (put K y)).comap g := by
  let L := I.map (put K x)
  let H := J.map (put K y)
  have he (a : R) : put K x a ∈ L ↔ g (put K x a) ∈ H := by
    rw [put_apply g hg,mem_extended x ⟨put_local x,rfl⟩,mem_extended y ⟨put_local y,rfl⟩]
    constructor
    · rintro ⟨n,hn⟩
      refine ⟨n,?_⟩
      rw [← hy,← map_pow,← map_mul]
      exact hf hn
    rintro ⟨n,hn⟩
    rw [← hy,← map_pow,← map_mul] at hn
    obtain ⟨m,hm⟩ := h.along _ hn
    exact ⟨m+n,by rwa [pow_add,mul_assoc]⟩
  ext z
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj x z
  have hx : IsUnit (put K x x ^ n) := (IsLocalization.Away.algebraMap_isUnit (S:=Loc x) x).pow n
  have hl : put K x x ^ n * z = put K x a := (mul_comm ..).trans ha
  change z ∈ L ↔ z ∈ H.comap g
  rw [← L.unit_mul_mem_iff_mem hx,← (H.comap g).unit_mul_mem_iff_mem hx,hl]
  exact he _

end Near
end SharpPeriods.AffineDescent


end

/-! # A criterion using denominators on the coordinate algebras -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Leray SharpPeriods.Subcover
open scoped Classical
namespace SharpPeriods.AffineDescent

variable {l : ℕ} {K : Type} [CommRing K] {A : Covering l K} {ι : Type}
    (P : Patches A ι) (a : Vertex l) (t : ι)

def Fits := ∀ i, Near (A.restrict _ _ (add_le a i)) (P.val i t) (A.ideal i) (A.ideal (addVertex a i))

theorem Fits.closed (h : Fits P a t) {S : Finset ι} (ht : t ∈ S) :
    (adjoin a (P.localize S)).Closed := by
  intro i
  let j := addVertex a i
  let e := add_le a i
  have hd : P.val i t ∣ P.product S i := Finset.dvd_prod_of_mem _ ht
  have he := (h i).grows hd
  have h₁ := P.restrict S i j e
  have h₂ := P.comm_arrow S i j e
  exact ⟨he.surj h₁ _ h₂,he.ideal h₁ _ h₂ (A.along i j e)⟩

variable {V : Finset (Vertex l)} (r : Index l) (ha : a ∈ V)

include ha in
theorem retract_add (i : Index l) :
    (retract V r).index (addVertex a i) = addVertex a ((retract V r).index i) := by
  have he : key V (addVertex a i) = insert ⟨a,ha⟩ (key V i) := by
    ext x
    simp only [key,Finset.mem_filter,Finset.mem_univ,true_and,set_addVertex,Finset.mem_insert,Subtype.ext_iff]
  apply setAt_injective
  change setAt (node V r (key V (addVertex a i))) = setAt (addVertex a (node V r (key V i)))
  rw [set_addVertex,set_node,set_node,he,Finset.image_insert,Finset.union_insert]

theorem cover_map {R T : Type} [CommRing R] [CommRing T] [Algebra K R] [Algebra K T]
    (f : R →ₐ[K] T) (I : Ideal R) (J : Ideal T) (h : I ≤ J.comap f) (p : ι → R)
    (e : Ideal.span (range p) ⊔ I = ⊤) : Ideal.span (range (f ∘ p)) ⊔ J = ⊤ := by
  have ht : (Ideal.span (range p) ⊔ I).map f = ⊤ := by rw [e,Ideal.map_top]
  rw [Ideal.map_sup,Ideal.map_span,← range_comp] at ht
  exact top_unique (ht.ge.trans (sup_le_sup_left (Ideal.map_le_iff_le_comap.mpr h) _))

variable (A : Covering l K) (V : Finset (Vertex l))

/-- A finite principal cover on which at least one retained chart contains
each basic open. The containment is tested by clearing denominators. -/
structure Trivializations where
  count : ℕ
  p : Fin count → A.ring r
  cover : Ideal.span (range p) ⊔ A.ideal r = ⊤
  chart : Fin count → ↥V
  near : ∀ t i (h : Le r i), Near (A.restrict _ _ (add_le (chart t).val i))
    (A.restrict _ _ h (p t)) (A.ideal i) (A.ideal (addVertex (chart t).val i))

end SharpPeriods.AffineDescent
