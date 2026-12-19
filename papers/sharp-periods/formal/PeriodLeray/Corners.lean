module

public import PeriodLeray.Deletion

@[expose] public section

/-! # The intersections above a fixed set of omitted vertices -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Refinement
open scoped Classical
namespace SharpPeriods.Leray

variable {m l : ℕ} (V : Finset (Vertex l))

abbrev Keys := Finset ↥V

def outside (j : Index l) := setAt j \ V

def key (j : Index l) : Keys V := Finset.univ.filter (fun a => a.val ∈ setAt j)

def node (r : Index l) (S : Keys V) : Index l :=
  index (setAt r ∪ S.image Subtype.val) (by
    obtain ⟨a,ha,h₀⟩ := active r
    exact ⟨a,Finset.mem_union_left _ ha,h₀⟩)

theorem set_node (r : Index l) (S : Keys V) : setAt (node V r S) = setAt r ∪ S.image Subtype.val :=
  setAt_index _ _

theorem node_base (r : Index l) : node V r ∅ = r := setAt_injective (by simp [set_node])

theorem below (r : Index l) (S : Keys V) : Le r (node V r S) := by
  rw [Le,set_node]
  exact Finset.subset_union_left

theorem node_mono (r : Index l) {S T : Keys V} (h : S ⊆ T) : Le (node V r S) (node V r T) := by
  rw [Le,set_node,set_node]
  exact Finset.union_subset_union (by rfl) (Finset.image_mono _ h)

theorem outside_mono {i j : Index l} (h : Le i j) : outside V i ⊆ outside V j :=
  Finset.sdiff_subset_sdiff_left V h

theorem outside_disjoint (j : Index l) : Disjoint (outside V j) V :=
  Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2

theorem reconstructed {r j : Index l} (h : outside V j = setAt r) : node V r (key V j) = j := by
  apply setAt_injective
  rw [set_node,← h]
  ext a
  simp only [Finset.mem_union,outside,Finset.mem_sdiff,Finset.mem_image,key,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro (⟨ha,_⟩ | ⟨b,hb,rfl⟩)
    · exact ha
    exact hb
  intro ha
  by_cases hV : a ∈ V
  · exact Or.inr ⟨⟨a,hV⟩,ha,rfl⟩
  exact Or.inl ⟨ha,hV⟩

variable {V} {r : Index l} (h : Disjoint (setAt r) V)
include h

theorem key_mem (S : Keys V) (a : ↥V) : a.val ∈ setAt (node V r S) ↔ a ∈ S := by
  rw [set_node,Finset.mem_union,or_iff_right (Finset.disjoint_right.mp h a.property)]
  simp

theorem key_node (S : Keys V) : key V (node V r S) = S := by
  ext a
  simp only [key,Finset.mem_filter,Finset.mem_univ,true_and,key_mem h]

theorem node_inj : Injective (node V r) := LeftInverse.injective (key_node h)

theorem outside_node (S : Keys V) : outside V (node V r S) = setAt r := by
  ext a
  simp only [outside,set_node,Finset.mem_sdiff,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro ⟨ha | ⟨b,_,rfl⟩,hv⟩
    · exact ha
    exact (hv b.property).elim
  intro ha
  exact ⟨Or.inl ha,Finset.disjoint_left.mp h ha⟩

theorem erase_node (S : Keys V) (a : ↥V) :
    setAt (node V r (S.erase a)) = (setAt (node V r S)).erase a.val := by
  rw [set_node,set_node,Finset.image_erase Subtype.val_injective,Finset.erase_union_distrib,
    Finset.erase_eq_of_notMem (Finset.disjoint_right.mp h a.property)]

end SharpPeriods.Leray


end

/-! # Decomposing a horizontal row by the omitted indices -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Refinement
open scoped Classical
namespace SharpPeriods.Leray

variable {l : ℕ} {V : Finset (Vertex l)} {r : Index l}
    (h : Disjoint (setAt r) V) {S : Keys V}

include h in
theorem face_adj {a : ↥V} (ha : a ∈ S) : Adj (node V r (S.erase a)) (node V r S) := by
  refine ⟨a.val,?_,?_⟩
  · rw [erase_node h]
    exact Finset.notMem_erase _ _
  rw [erase_node h,Finset.insert_erase ((key_mem h _ _).mpr ha)]

include h in
theorem face_all {i : Index l} (hi : Adj i (node V r S)) (ho : outside V i = setAt r) :
    ∃ a ∈ S, node V r (S.erase a) = i := by
  obtain ⟨a,ha,hc⟩ := hi
  have hj : a ∈ setAt (node V r S) := by rw [hc];exact Finset.mem_insert_self ..
  have hv : a ∈ V := by
    by_contra! he
    have hg : a ∈ outside V (node V r S) := Finset.mem_sdiff.mpr ⟨hj,he⟩
    rw [outside_node h,← ho] at hg
    exact ha (Finset.mem_sdiff.mp hg).1
  let v : ↥V := ⟨a,hv⟩
  refine ⟨v,(key_mem h _ _).mp hj,setAt_injective ?_⟩
  rw [erase_node h,hc,show v.val = a from rfl,Finset.erase_insert ha]

variable {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering l K) (n : ℕ)

def AtLeast (V : Finset (Vertex l)) (p : ℕ) (u : A.cochains.Cochain) :=
  ∀ i, (outside V i).card < p → u n i = 0

theorem AtLeast.horizontal {p : ℕ} {u : A.cochains.Cochain} (hu : AtLeast A n V p u) :
    AtLeast A n V p (A.cochains.H u) := by
  intro j hj
  rw [Hartshorne.Algebras.H_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases he : Adj i j
  · rw [hu i ((Finset.card_le_card (outside_mono _ he.subset)).trans_lt hj),map_zero]
  rw [edge,coefficient_zero he,map_zero,zero_smul,LinearMap.zero_apply]

abbrev Row (V : Finset (Vertex l)) (r : Index l) := ∀ S : Keys V, A.cochains.Space n (node V r S)

def take (V : Finset (Vertex l)) (r : Index l) (u : A.cochains.Cochain) : Row A n V r :=
  fun S => u n (node V r S)

def delta (V : Finset (Vertex l)) (r : Index l) (v : Row A n V r) : Row A n V r := fun S =>
  ∑ i ∈ S, A.cochains.edge n (node V r (S.erase i)) (node V r S) (v (S.erase i))

include h in
theorem take_horizontal (u : A.cochains.Cochain) (hu : AtLeast A n V (setAt r).card u) :
    take A n V r (A.cochains.H u) = delta A n V r (take A n V r u) := by
  funext S
  let j := node V r S
  let g := fun i => A.cochains.edge n i j (u n i)
  let T := Finset.univ.filter fun i => Adj i j ∧ outside V i = setAt r
  have he : ∑ i ∈ T, g i = ∑ i, g i := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    by_cases hc : Adj i j
    · have hn : outside V i ≠ setAt r := fun e => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,e⟩)
      have hl : outside V i ⊆ setAt r := (outside_mono _ hc.subset).trans (outside_node h S).le
      dsimp only [g]
      rw [hu i (Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hl,hn⟩)),map_zero]
    simp only [g,edge,coefficient_zero hc,map_zero,zero_smul,LinearMap.zero_apply]
  change (∑ i, g i) = ∑ a ∈ S, g (node V r (S.erase a))
  rw [← he]
  symm
  refine Finset.sum_bij (fun a _ => node V r (S.erase a)) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,face_adj h ha,outside_node h _⟩
  · intro a ha b _ hab
    by_contra! hne
    have hp := Finset.mem_erase.mpr ⟨hne,ha⟩
    rw [← node_inj h hab] at hp
    exact Finset.notMem_erase _ _ hp
  intro i hi
  obtain ⟨hc,ho⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨a,ha,hh⟩ := face_all h hc ho
  exact ⟨a,ha,hh⟩

end SharpPeriods.Leray


end

/-! # Prescribing a cochain on disjoint corners -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open scoped Classical
namespace SharpPeriods.Leray

variable {l : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering l K) (n : ℕ)
    (V : Finset (Vertex l)) (U : Set (Index l)) (p : ℕ)

abbrev Core := {r : Index l // r ∈ U ∧ Disjoint (setAt r) V ∧ (setAt r).card = p}

def indexAt (z : Core V U p × Keys V) := node V z.1.val z.2

theorem index_inj : Injective (indexAt V U p) := by
  rintro ⟨r,S⟩ ⟨j,T⟩ he
  have hi := congrArg (outside V) he
  simp only [indexAt,outside_node r.2.2.1,outside_node j.2.2.1] at hi
  have : r = j := Subtype.ext (setAt_injective hi)
  subst j
  exact congrArg (r,·) (node_inj r.2.2.1 he)

variable (w : ∀ c : Core V U p, Row A n V c.val)

def patch : A.cochains.Cochain := Pi.single n
  (∑ z : Core V U p × Keys V,Pi.single (M:=A.cochains.Space n) (indexAt V U p z) (w z.1 z.2))

theorem take_patch (c : Core V U p) : take A n V c.val (patch A n V U p w) = w c := by
  funext S
  change patch A n V U p w n (indexAt V U p (c,S)) = _
  rw [patch,Pi.single_eq_same,Finset.sum_apply,Finset.sum_eq_single (c,S)]
  · exact Pi.single_eq_same ..
  · intro z _ h
    exact Pi.single_eq_of_ne ((index_inj V U p).ne h.symm) _
  simp

theorem patch_off {j : Index l} (h : j ∉ Set.range (indexAt V U p)) (q : ℕ) :
    patch A n V U p w q j = 0 := by
  by_cases he : q = n
  · subst q
    rw [patch,Pi.single_eq_same,Finset.sum_apply]
    exact Finset.sum_eq_zero fun z _ => Pi.single_eq_of_ne (fun hi => h ⟨z,hi.symm⟩) _
  rw [patch,Pi.single_eq_of_ne he]
  rfl

theorem patch_supp (hU : Upper U) : patch A n V U p w ∈ supported A U := by
  intro q j hj
  apply patch_off
  rintro ⟨⟨r,S⟩,rfl⟩
  exact hj (hU _ _ (below V r.val S) r.2.1)

theorem patch_ge : AtLeast A n V p (patch A n V U p w) := by
  intro j hj
  apply patch_off
  rintro ⟨⟨r,S⟩,rfl⟩
  rw [indexAt,outside_node r.2.2.1,r.2.2.2] at hj
  exact lt_irrefl _ hj

def Splits := ∀ i ∈ U, ∃ r ∈ U, outside V i = setAt r

theorem covers (h : Splits V U) {j : Index l} (hj : j ∈ U) (he : (outside V j).card = p) :
    j ∈ Set.range (indexAt V U p) := by
  obtain ⟨r,hr,hc⟩ := h j hj
  exact ⟨(⟨r,hr,hc ▸ outside_disjoint V j,hc ▸ he⟩,key V j),reconstructed V hc⟩

end SharpPeriods.Leray
