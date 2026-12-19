module

public import Mathlib.Topology.NoetherianSpace
public import PeriodGeneral.Theorem
public import PeriodLocalPeriods.Intrinsic

@[expose] public section

/-!
# Sharp period languages by Noetherian induction

A generator is given as a subset of real coordinate space with a
map to a base. On each irreducible closed subset of the base, its
restriction away from some smaller closed subset must have a
period presentation. The map itself can be arbitrary.

`RegularPieces.strata` gives a finite disjoint partition into
irreducible locally closed pieces, each with a period presentation
of the corresponding restriction. For schemes, `algebraic` checks
the condition at the generic point of each irreducible closed
subset. `on_image` also works for a non-quasi-compact base when a
finite semialgebraic incidence covers the parameters.

`intrinsic` and `projective` give the simultaneous conclusions of
`LocalPeriods.LocalClass.Conclusion` for any intermediate language.
The induction gives no numerical bound on the size of a partition.
It requires a presentation on the generic piece of every
irreducible closed subset, including those in the exceptional locus.
-/

namespace SharpPeriods.Strata

open Set TopologicalSpace
open scoped Topology Classical

set_option autoImplicit false

noncomputable section

variable {α : Type*} [TopologicalSpace α]

/-! ## Isolating a dense open in one irreducible component -/

section Peel

/-- An irreducible component and a proper closed remainder. -/
theorem component [NoetherianSpace α] (Z : Closeds α) (h : Z ≠ ⊥) :
    ∃ U V : Closeds α, IsIrreducible (U : Set α) ∧ V < Z ∧ U ⊔ V = Z := by
  let valid (s : Finset (Closeds α)) := (∀ u ∈ s, IsIrreducible (u : Set α)) ∧ s.sup id = Z
  have he : ∃ k, ∃ s, valid s ∧ s.card = k := by
    obtain ⟨s,hg,hs⟩ := NoetherianSpace.exists_finset_irreducible Z
    exact ⟨_,s,⟨fun u hu => hg ⟨u,hu⟩,hs.symm⟩,rfl⟩
  obtain ⟨s,⟨hg,hs⟩,hk⟩ := Nat.find_spec he
  have hn : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun hh => h (by rw [← hs,hh,Finset.sup_empty]))
  obtain ⟨u,hu⟩ := hn
  let t := s.erase u
  have ht : u ⊔ t.sup id = Z := by
    rw [← Finset.insert_erase hu,Finset.sup_insert] at hs
    exact hs
  refine ⟨u,t.sup id,hg u hu,lt_of_le_of_ne (ht ▸ le_sup_right) ?_,ht⟩
  intro e
  have hd : valid t := ⟨fun v hv => hg v (Finset.mem_of_mem_erase hv),e⟩
  have hb : s.card ≤ t.card := hk.trans_le (Nat.find_min' he ⟨t,hd,rfl⟩)
  exact (Finset.card_erase_lt_of_mem hu).not_ge hb

/-- The larger generic set carries the original period presentation.
Removing a further closed subset makes the pieces disjoint. -/
structure Step (α : Type*) [TopologicalSpace α] where
  high : Closeds α
  low : Closeds α
  removed : Closeds α
  nested : removed ≤ low
  strict : low < high
  irreducible : IsIrreducible (high : Set α)

def Step.part (s : Step α) := (s.high : Set α) \ s.low

def Step.envelope (s : Step α) := (s.high : Set α) \ s.removed

theorem Step.inside (s : Step α) : s.part ⊆ s.envelope := fun _ h => ⟨h.1,fun v => h.2 (s.nested v)⟩

theorem Step.locallyClosed (s : Step α) : IsLocallyClosed s.part :=
  s.high.isClosed.isLocallyClosed.inter s.low.isClosed.isOpen_compl.isLocallyClosed

theorem Step.dense (s : Step α) : closure s.part = s.high := by
  refine Subset.antisymm (closure_minimal (fun _ h => h.1) s.high.isClosed) ?_
  have hu : (s.high : Set α) ⊆ closure s.part ∪ s.low := by
    intro x hx
    by_cases h : x ∈ s.low
    · exact Or.inr h
    · exact Or.inl (subset_closure ⟨hx,h⟩)
  exact (isPreirreducible_iff_isClosed_union_isClosed.mp s.irreducible.2 _ _
    isClosed_closure s.low.isClosed hu).resolve_right s.strict.not_ge

theorem Step.irreducible_part (s : Step α) : IsIrreducible s.part :=
  isIrreducible_iff_closure.mp (s.dense.symm ▸ s.irreducible)

variable (P : Set α → Prop)

/-- On every irreducible closed subset there is a dense open
piece admitting the specified presentation. -/
def Generic : Prop := ∀ Z : Closeds α, IsIrreducible (Z : Set α) →
  ∃ W : Closeds α, W < Z ∧ P ((Z : Set α) \ W)

variable {P}

theorem Generic.peel [NoetherianSpace α] (g : Generic P) (Z : Closeds α) (hz : Z ≠ ⊥) :
    ∃ (t : Step α) (R : Closeds α), R < Z ∧ t.high ≤ Z ∧ P t.envelope ∧ t.part = (Z : Set α) \ R := by
  obtain ⟨U,V,hi,hv,he⟩ := component Z hz
  obtain ⟨W,hw,hp⟩ := g U hi
  have hu : U ≤ Z := he ▸ le_sup_left
  let R := W ⊔ V
  have hn : ¬ U ≤ R := by
    intro h
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hi.2 _ _ W.isClosed V.isClosed h with h|h
    · exact hw.not_ge h
    · exact hv.not_ge (he ▸ sup_le h le_rfl)
  let t : Step α := ⟨U,U ⊓ R,W,le_inf hw.le le_sup_left,inf_lt_left.mpr hn,hi⟩
  have hr : R < Z := lt_of_le_of_ne (sup_le (hw.le.trans hu) hv.le) (fun e => hn (hu.trans e.ge))
  refine ⟨t,R,hr,hu,hp,?_⟩
  rw [← he]
  ext x
  change (x ∈ U ∧ ¬ (x ∈ U ∧ (x ∈ W ∨ x ∈ V))) ↔ ((x ∈ U ∨ x ∈ V) ∧ ¬ (x ∈ W ∨ x ∈ V))
  tauto

end Peel

/-! ## Noetherian induction with a finite disjoint refinement -/

section Cover

structure Partition (P : Set α → Prop) (Z : Closeds α) where
  pieces : Finset (Step α)
  bounded : ∀ s ∈ pieces, s.high ≤ Z
  generic : ∀ s ∈ pieces, P s.envelope
  covers : ∀ x ∈ Z, ∃ s ∈ pieces, x ∈ s.part
  unique : ∀ s ∈ pieces, ∀ t ∈ pieces, ∀ x, x ∈ s.part → x ∈ t.part → s = t

variable {P : Set α → Prop} {Z : Closeds α}

theorem Partition.envelopes (T : Partition P Z) (x : α) : x ∈ Z ↔ ∃ s ∈ T.pieces, x ∈ s.envelope := by
  constructor
  · intro h
    obtain ⟨s,hs,hx⟩ := T.covers x h
    exact ⟨s,hs,s.inside hx⟩
  · exact fun ⟨s,hs,hx⟩ => T.bounded s hs hx.1

theorem Generic.partition [NoetherianSpace α] (g : Generic P) (Z : Closeds α) : Nonempty (Partition P Z) := by
  induction Z using WellFoundedLT.induction with
  | ind Z ih =>
    by_cases he : Z = ⊥
    · subst Z
      exact ⟨⟨∅,by simp,by simp,fun _ h => h.elim,by simp⟩⟩
    obtain ⟨a,R,hr,ha,hp,hx⟩ := g.peel Z he
    obtain ⟨T⟩ := ih R hr
    refine ⟨⟨insert a T.pieces,?_,?_,?_,?_⟩⟩
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl|hs
      · exact ha
      · exact (T.bounded s hs).trans hr.le
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl|hs
      · exact hp
      · exact T.generic s hs
    · intro x hz
      by_cases h : x ∈ R
      · obtain ⟨s,hs,hv⟩ := T.covers x h
        exact ⟨s,Finset.mem_insert_of_mem hs,hv⟩
      · exact ⟨a,Finset.mem_insert_self _ _,hx.symm ▸ ⟨hz,h⟩⟩
    · intro s hs t ht x hu hv
      have hf : x ∈ a.part → x ∉ R := fun h => (hx ▸ h).2
      rcases Finset.mem_insert.mp hs with e|hs' <;> rcases Finset.mem_insert.mp ht with et|ht'
      · exact e.trans et.symm
      · exact (hf (e ▸ hu) (T.bounded _ ht' hv.1)).elim
      · exact (hf (et ▸ hv) (T.bounded _ hs' hu.1)).elim
      · exact T.unique _ hs' _ ht' x hu hv

end Cover

/-! ## Finite period presentations of the generic restrictions -/

open SharpLN.LN SharpLN.Filtration Boxes Converse LocalPeriods

variable {n m : ℕ}

section Model

open CategoryTheory AlgebraicGeometry
open scoped Schemes

/-- The permitted operations on the generators are finite. Maps
can be definable in the period language with certified branches. -/
inductive Presented : (n : ℕ) → Set (RealSpace n) → Prop where
  | local_section {S A B : Schemes.Space} [LocallyOfFiniteType S.hom] {p : A ⟶ S} {f : B ⟶ A}
      [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
      {k b : ℕ} {V : Opens S.left} {z : LocalClass.Section p f k V}
      {D : Set (RealSpace b)} {u : C(D, Schemes.Point S)} {ι : Type} {l : RealSpace b → ι} {v : RealSpace b → ℂ} :
      (∀ x, Schemes.origin (u x) ∈ V) → LocalPeriods.Semialgebraic u l →
        LocalClass.Along (z := z) (u := u) (l := l) v → Presented (b+2) (LocalClass.graph D v)
  | intrinsic {n F D : ℕ} {X : Set (RealSpace n)} {J : ℕ → ℕ} :
      LocalClass.Generated J n X F D → Presented n X
  | projective {n F D : ℕ} {X : Set (RealSpace n)} {J : ℕ → ℕ} :
      Realized.Projective J n X F D → Presented n X
  | horizontal {n : ℕ} {X : Set (RealSpace n)} : General.Branch n X → Presented n X
  | signs {n d : ℕ} {X : Set (RealSpace n)} : Volumes.Signs X d → Presented n X
  | empty (n : ℕ) : Presented n ∅
  | union {n : ℕ} {X Y : Set (RealSpace n)} : Presented n X → Presented n Y → Presented n (X ∪ Y)
  | diff {n : ℕ} {X Y : Set (RealSpace n)} : Presented n X → Presented n Y → Presented n (X \ Y)
  | image {n m : ℕ} {X U : Set (RealSpace n)} {f : RealSpace n → RealSpace m} {J : ℕ → ℕ} :
      Presented n X → X ⊆ U → Def (General.Generators J) (Cycles.mapGraph U f) → Presented m (f '' X)

theorem map_image {L : Assignment} {X U : Set (RealSpace n)} {f : RealSpace n → RealSpace m}
    (hx : Def L X) (hu : X ⊆ U) (hg : Def L (Cycles.mapGraph U f)) : Def L (f '' X) := by
  let W := (initial : RealSpace (n+m) → RealSpace n) ⁻¹' X ∩ Cycles.mapGraph U f
  have hw : Def L W := (hx.preimage_comp (Fin.castAdd m)).inter hg
  have he : f '' X = suffix '' W := by
    ext y
    constructor
    · rintro ⟨x,h,rfl⟩
      refine ⟨Fin.append x (f x),?_,suffix_append ..⟩
      change initial _ ∈ X ∧ initial _ ∈ U ∧ suffix _ = f (initial _)
      rw [initial_append,suffix_append]
      exact ⟨h,hu h,rfl⟩
    · rintro ⟨z,⟨hx,_,he⟩,rfl⟩
      exact ⟨_,hx,he.symm⟩
  have es : (suffix : RealSpace (n+m) → RealSpace m) = fun x => x ∘ Fin.natAdd n := by
    ext x i
    rw [← append_split x,suffix_append,Function.comp_apply,Fin.append_right]
  rw [he,es]
  exact hw.image_comp (Fin.natAdd n)

theorem Presented.definable {X : Set (RealSpace n)} (h : Presented n X) : Def Leaves X := by
  induction h with
  | local_section hu hl h =>
    have hs := LocalClass.scope id
    exact ((Common.in_box_iff _).mp hs.1) _ _ (LocalClass.any_section hu hl h hs.2.integrals)
  | intrinsic h => exact ((Common.in_box_iff _).mp (LocalClass.scope _).1).atom h
  | projective h => exact ((Common.in_box_iff _).mp (Realized.scope_projective _).1).atom h
  | horizontal h => exact h.definable
  | signs h => exact Def.signs _ h
  | empty => exact definable_empty
  | union _ _ hx hy => exact hx.union hy
  | diff _ _ hx hy => exact hx.inter hy.compl
  | image _ hu hg hx => exact map_image hx hu ((Common.in_box_iff _).mp (General.scope _).1 _ _ hg)

theorem Presented.unions {ι : Type*} (s : Finset ι) (X : ι → Set (RealSpace n))
    (h : ∀ i ∈ s, Presented n (X i)) : Presented n (⋃ i ∈ s, X i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Presented.empty n
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self _ _)).union (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

end Model

/-! ## A finite stratification of the generator graph -/

section Slice

variable {X : Set (RealSpace n)} (u : X → α)

def slice (V : Set α) := {x | ∃ h : x ∈ X, u ⟨x,h⟩ ∈ V}

omit [TopologicalSpace α] in
theorem slice_univ : slice u univ = X := by ext; simp [slice]

omit [TopologicalSpace α] in
theorem slice_diff (V W : Set α) : slice u (V \ W) = slice u V \ slice u W := by
  ext x
  constructor
  · rintro ⟨h,hv,hw⟩
    exact ⟨⟨h,hv⟩,fun ⟨_,g⟩ => hw g⟩
  · rintro ⟨⟨h,hv⟩,hw⟩
    exact ⟨h,hv,fun g => hw ⟨h,g⟩⟩

def RegularPieces := Generic (fun V => Presented n (slice u V))

variable {u} [NoetherianSpace α] (h : RegularPieces u)

include h in
theorem RegularPieces.closed (Z : Closeds α) : Presented n (slice u Z) := by
  obtain ⟨T⟩ := Generic.partition h Z
  have he : slice u Z = ⋃ s ∈ T.pieces, slice u s.envelope := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨hx,hz⟩
      obtain ⟨s,hs,hv⟩ := (T.envelopes _).mp hz
      exact ⟨s,hs,hx,hv⟩
    · rintro ⟨s,hs,hx,hv⟩
      exact ⟨hx,T.bounded s hs hv.1⟩
  rw [he]
  exact Presented.unions _ _ T.generic

include h in
theorem RegularPieces.locallyClosed {V : Set α} (hv : IsLocallyClosed V) : Presented n (slice u V) := by
  obtain ⟨A,B,ha,hb,rfl⟩ := hv
  rw [show A ∩ B = B \ Aᶜ by ext; simp [and_comm],slice_diff]
  exact (h.closed ⟨B,hb⟩).diff (h.closed ⟨_,ha.isClosed_compl⟩)

include h in
theorem RegularPieces.strata (Z : Closeds α) :
    ∃ T : Partition (fun V => Presented n (slice u V)) Z, ∀ s ∈ T.pieces, Presented n (slice u s.part) :=
  ⟨(Generic.partition h Z).some,fun s _ => h.locallyClosed s.locallyClosed⟩

include h in
theorem RegularPieces.presented : Presented n X := by
  rw [← slice_univ u]
  exact h.closed ⊤

include h in
theorem RegularPieces.definable : Def Leaves X := h.presented.definable

end Slice

/-! ## Simultaneous sharpness from generic period presentations -/

section Language

/-- Each graph may use its own Noetherian base and parameter map.
There is no requirement that the map itself be definable. -/
inductive Stratified (X : Set (RealSpace n)) : Prop where
  | of_generic {S : Type} [TopologicalSpace S] [NoetherianSpace S] (u : X → S) :
      RegularPieces u → Stratified X

theorem Stratified.presented {X : Set (RealSpace n)} (h : Stratified X) : Presented n X := by
  obtain ⟨_,h⟩ := h
  exact h.presented

theorem Presented.stratified {X : Set (RealSpace n)} (h : Presented n X) : Stratified X := by
  refine .of_generic (fun _ => ()) fun Z hz => ?_
  have he : (Z : Set Unit) = univ := eq_univ_of_forall fun x => by
    obtain ⟨y,hy⟩ := hz.1
    exact Subsingleton.elim y x ▸ hy
  refine ⟨⊥,bot_lt_iff_ne_bot.mpr (Closeds.coe_nonempty.mp hz.1),?_⟩
  rw [he,Closeds.coe_bot,sdiff_empty]
  change Presented n (slice (fun _ : X => ()) univ)
  rwa [slice_univ]

def Atoms (L : Assignment) := ∀ n X F D, L n X F D → Stratified X

variable {L R : Assignment} (J : ℕ → ℕ)

theorem Atoms.included (h : Atoms R) : Included R Leaves :=
  of_atoms fun n X F D hx => (h n X F D hx).presented.definable

theorem projective (h : Atoms R) (hl : Included (Realized.Projective J) L) (hr : Included L R) :
    LocalClass.Conclusion L :=
  LocalClass.conclusion ((Realized.scope_iff J L).mpr ⟨hl,fun n X hx => h.included n X (hr n X hx)⟩)

theorem intrinsic (h : Atoms R) (hl : Included (LocalClass.Generated J) L) (hr : Included L R) :
    LocalClass.Conclusion L :=
  projective J h (fun n X hx => hl n X ((LocalClass.same_projective J J n X).mpr hx)) hr

/-- The numerical tags name the additional generators. Uniform
prices for periods are supplied by the resulting sharp filtration. -/
def Generated : Assignment := fun n X F D => F = n ∧ D = 1 ∧ Stratified X

theorem atoms : Atoms Generated := fun _ _ _ _ h => h.2.2

theorem contains : Included (LocalClass.Generated J) Generated := by
  apply of_atoms
  intro n X F D hx
  exact Language.definable_of_cost (Cost.atom (show Generated n X n 1 from ⟨rfl,rfl,(Presented.intrinsic hx).stratified⟩))

theorem sharp : LocalClass.Conclusion Generated :=
  intrinsic id atoms (contains id) (fun _ _ h => h)

theorem adjoin (h : Atoms R) (hl : Common.Scope L) : LocalClass.Conclusion (Templates.Together L R) :=
  LocalClass.conclusion (hl.together ((Common.in_box_iff _).mpr h.included))

end Language

/-! ## Generic points of finite type algebraic bases -/

section Points

/-- In the Zariski topology it suffices to check one open
neighborhood of each scheme point inside its own closure. -/
def AtPoints (P : Set α → Prop) := ∀ x : α, ∃ U : Opens α, x ∈ U ∧ P (closure {x} ∩ U)

theorem atPoints_iff [QuasiSober α] (P : Set α → Prop) : AtPoints P ↔ Generic P := by
  constructor
  · intro h Z hz
    let x := hz.genericPoint
    obtain ⟨U,hu,hp⟩ := h x
    have he : closure {x} = Z := hz.closure_genericPoint Z.isClosed
    let W : Closeds α := ⟨(Z : Set α) ∩ (U : Set α)ᶜ,Z.isClosed.inter U.isOpen.isClosed_compl⟩
    have hx : x ∈ Z := (hz.isGenericPoint_genericPoint Z.isClosed).mem
    refine ⟨W,lt_of_le_of_ne inter_subset_left (fun e => (show x ∈ W from e.symm ▸ hx).2 hu),?_⟩
    have eqn : (Z : Set α) \ W = closure {x} ∩ U := by
      rw [he]; ext y
      change (y ∈ Z ∧ ¬(y ∈ Z ∧ y ∉ U)) ↔ (y ∈ Z ∧ y ∈ U)
      tauto
    rwa [eqn]
  · intro h x
    let Z : Closeds α := ⟨closure {x},isClosed_closure⟩
    obtain ⟨W,hw,hp⟩ := h Z isIrreducible_singleton.closure
    refine ⟨⟨(W : Set α)ᶜ,W.isClosed.isOpen_compl⟩,?_,hp⟩
    exact fun hx => hw.not_ge (closure_minimal (singleton_subset_iff.mpr hx) W.isClosed)

open AlgebraicGeometry

theorem noetherian (S : Schemes.Space) [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] : NoetherianSpace S.left := by
  let : IsLocallyNoetherian S.left := LocallyOfFiniteType.isLocallyNoetherian S.hom
  let : CompactSpace S.left := ⟨QuasiCompact.isCompact_preimage (f := S.hom) _ isOpen_univ isCompact_univ⟩
  let : IsNoetherian S.left := ⟨⟩
  infer_instance

theorem algebraic (S : Schemes.Space) [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
    {X : Set (RealSpace n)} (u : X → Schemes.Point S)
    (h : AtPoints (fun V => Presented n (slice (Schemes.origin ∘ u) V))) : Stratified X :=
  letI := noetherian S
  .of_generic _ ((atPoints_iff _).mp h)

end Points

/-! ## Noetherianity on the image of the parameter map -/

section Image

variable {X : Set (RealSpace n)} {u : X → α}

theorem RegularPieces.restrict (h : RegularPieces u) {V : Set α} (f : X → V) (hf : ∀ x, (f x).val = u x) :
    RegularPieces f := by
  intro Z hz
  let Y : Closeds α := ⟨closure (Subtype.val '' (Z : Set V)),isClosed_closure⟩
  have he : Subtype.val ⁻¹' (Y : Set α) = (Z : Set V) :=
    (Topology.IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image _).symm.trans Z.isClosed.closure_eq
  obtain ⟨W,hw,hp⟩ := h Y (hz.image _ continuous_subtype_val.continuousOn).closure
  let T : Closeds V := ⟨Subtype.val ⁻¹' (W : Set α), W.isClosed.preimage continuous_subtype_val⟩
  have ht : T ≤ Z := by
    intro x hx
    change x ∈ (Z : Set V)
    rw [← he]
    exact hw.le hx
  refine ⟨T,lt_of_le_of_ne ht ?_,?_⟩
  · intro e
    apply hw.not_ge
    refine closure_minimal ?_ W.isClosed
    rintro _ ⟨x,hx,rfl⟩
    exact (show x ∈ T from e.symm ▸ hx)
  · have eqn : slice f ((Z : Set V) \ T) = slice u ((Y : Set α) \ W) := by
      rw [← he]
      ext x
      change (∃ h, (f ⟨x,h⟩).val ∈ Y ∧ (f ⟨x,h⟩).val ∉ W) ↔ (∃ h, u ⟨x,h⟩ ∈ Y ∧ u ⟨x,h⟩ ∉ W)
      simp only [hf]
    change Presented n (slice f _)
    rwa [eqn]

open AlgebraicGeometry
open scoped Schemes

variable {S : Schemes.Space} {D : Set (RealSpace m)} {p : C(D,Schemes.Point S)} {ι : Type} {l : RealSpace m → ι}

theorem noetherian_image (h : LocalPeriods.Semialgebraic p l) : NoetherianSpace (range (Schemes.origin ∘ p)) := by
  obtain ⟨I,hI,P,hP,_⟩ := h
  let _ := hI
  let U (i) := range (P i).patch.enter.left
  have (i : I) : NoetherianSpace (U i) := by
    let _ : IsNoetherianRing (P i).patch.ring :=
      isNoetherianRing_of_surjective _ _ (P i).frame.π.toRingHom (P i).frame.onto
    let _ : NoetherianSpace (Schemes.affine (P i).patch.ring).left :=
      inferInstanceAs (NoetherianSpace (PrimeSpectrum (P i).patch.ring))
    exact NoetherianSpace.range _ (P i).patch.enter.left.continuous
  let _ := NoetherianSpace.iUnion U
  apply NoetherianSpace.of_subset (W := ⋃ i,U i)
  rintro _ ⟨x,rfl⟩
  obtain ⟨i,t,ht⟩ := hP x
  exact mem_iUnion.mpr ⟨i,Schemes.origin t,congrArg Schemes.origin ht⟩

/-- A finite chart description of the parameter incidence suffices
even on a base that is not quasi-compact. -/
theorem on_image (h : LocalPeriods.Semialgebraic p l) (v : X → D)
    (g : AtPoints (fun V => Presented n (slice (Schemes.origin ∘ p ∘ v) V))) : Stratified X := by
  let _ := noetherian_image h
  let f (x : X) : range (Schemes.origin ∘ p) := ⟨_,v x,rfl⟩
  have ht : RegularPieces (Schemes.origin ∘ p ∘ v) := (atPoints_iff _).mp g
  exact .of_generic f (ht.restrict f (fun _ => rfl))

end Image

/-! ## Sharp period languages by Noetherian induction -/

section Closed

open AlgebraicGeometry
open scoped Schemes

structure Claims : Prop where
  stratification : ∀ (S : Type) [TopologicalSpace S] [NoetherianSpace S] (n : ℕ) (X : Set (RealSpace n))
    (u : X → S), RegularPieces u → ∀ Z : Closeds S,
      ∃ T : Partition (fun V => Presented n (slice u V)) Z, ∀ s ∈ T.pieces, Presented n (slice u s.part)
  algebraic_base : ∀ (S : Schemes.Space) [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
    (n : ℕ) (X : Set (RealSpace n)) (u : X → Schemes.Point S),
    AtPoints (fun V => Presented n (slice (Schemes.origin ∘ u) V)) → Stratified X
  incidence : ∀ (S : Schemes.Space) (n m : ℕ) (X : Set (RealSpace n)) (D : Set (RealSpace m))
    (p : C(D,Schemes.Point S)) (ι : Type) (l : RealSpace m → ι) (v : X → D), LocalPeriods.Semialgebraic p l →
    AtPoints (fun V => Presented n (slice (Schemes.origin ∘ p ∘ v) V)) → Stratified X
  intermediate : ∀ (J : ℕ → ℕ) (L R : Assignment), Atoms R → Included L R →
    (Included (LocalClass.Generated J) L ∨ Included (Realized.Projective J) L) → LocalClass.Conclusion L
  generated : LocalClass.Conclusion Generated

theorem verified : Claims where
  stratification _ _ _ _ _ _ h := h.strata
  algebraic_base S _ _ _ _ u := algebraic S u
  incidence _ _ _ _ _ _ _ _ v h := on_image h v
  intermediate J _ _ h hr hl := hl.elim (fun hi => intrinsic J h hi hr) (fun hp => projective J h hp hr)
  generated := sharp

end Closed

end
end SharpPeriods.Strata
