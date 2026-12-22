module

public import Speissegger.Limits.Grid

@[expose] public section

/-!
# Sets that fail the iterated interior test

Each such definable set of positive arity is covered by
finitely many definable images from one fewer coordinate.
A covering map itself may have values outside the set.
-/

noncomputable section
open Set Filter Topology Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Limits

set_option autoImplicit false

variable {A E F : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {L : Set Atom}

structure Graphs (L : Set Atom) (S : Set (A × ℝ)) where
  Index : Type
  [finite : Finite Index]
  f : Index → A → ℝ
  named : ∀ i, DefMap L univ (f i)
  covers : ∀ a t, (a,t) ∈ S → ∃ i, f i a = t

attribute [instance] Graphs.finite

theorem graphs (ht : Tests L) {S : Set (A × ℝ)} (hs : Definable L S)
    (hf : ∀ a, (sliceAt S a).Finite) : Nonempty (Graphs L S) := by
  obtain ⟨D⟩ := pieces ht hs
  let _ := D.finite
  have h (j : D.Index) (a : A) : (sliceAt (D.piece j) a).Subsingleton :=
    (hf a).countable.isTotallyDisconnected _ (fun _ hy => (D.cover _).mpr ⟨j,hy⟩) (D.conn j a)
  choose f he hk using fun j => COne.function_of_unique (D.definable j) (h j)
  refine ⟨⟨D.Index,f,he,fun a t ht => ?_⟩⟩
  obtain ⟨j,hj⟩ := (D.cover _).mp ht
  exact ⟨j,hk j _ _ hj⟩

structure Charts (L : Set Atom) (A : Type)
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] (S : Set E) where
  Index : Type
  [finite : Finite Index]
  f : Index → A → E
  named : ∀ i, DefMap L univ (f i)
  covers : ∀ x ∈ S, ∃ i y, f i y = x

attribute [instance] Charts.finite

theorem Charts.restrict {S C : Set E} (h : Charts L A S) (hs : Definable L S) (hc : Tested L A C) :
    Definable L (C ∩ S) := by
  have he : C ∩ S = (⋃ i, h.f i '' (h.f i ⁻¹' C)) ∩ S := by
    ext x
    refine and_congr_left fun hx => ⟨fun hc => ?_,fun hk => ?_⟩
    · obtain ⟨i,y,rfl⟩ := h.covers x hx
      exact mem_iUnion_of_mem i ⟨y,hc,rfl⟩
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hk
    exact hy
  rw [he]
  exact (Definable.finite_iUnion fun i => ((h.named i).restrict (hc _ (h.named i)) (subset_univ _)).image).inter hs

variable {n : ℕ}

def cylinder (S : Set (Coord (n+1))) := {x | ((append n).symm x).1 ∈ base S}

theorem add_graphs (ht : Tests L) {S : Set (Coord (n+1))} (hs : Definable L S)
    (K : Charts L (Coord n) (cylinder S)) : Nonempty (Charts L (Coord n) S) := by
  let e := append n
  let U := {w : Coord n × ℝ | e w ∈ S ∧ w.1 ∉ base S}
  have hu : Definable L U := ((linear_map e).test hs).inter (DefMap.var.fst.test (base_definable hs)).compl
  have hfin (a : Coord n) : (sliceAt U a).Finite := by
    apply COne.finite_of_empty_int ht (COne.slice_definable hu a)
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply (interior_subset hx).2
    exact ⟨x,interior_mono (fun y hy => hy.1) hx⟩
  obtain ⟨D⟩ := graphs ht hu hfin
  let g := fun j x => e (x,D.f j x)
  have hg (j) : DefMap L univ (g j) := (DefMap.var.pair (D.named j)).map (linear_map e)
  let f : K.Index ⊕ D.Index → Coord n → Coord (n+1) := Sum.elim K.f g
  refine ⟨⟨_,f,?_,?_⟩⟩
  · rintro (j | j)
    · exact K.named j
    exact hg j
  intro x hx
  by_cases hc : x ∈ cylinder S
  · obtain ⟨i,y,h⟩ := K.covers x hc
    exact ⟨.inl i,y,h⟩
  let w := e.symm x
  have hw : e w = x := e.apply_symm_apply x
  obtain ⟨i,hi⟩ := D.covers w.1 w.2 ⟨hw.symm ▸ hx,hc⟩
  refine ⟨.inr i,w.1,?_⟩
  change e (w.1,D.f i w.1) = x
  rwa [hi]

theorem small_charts (ht : Tests L) {S : Set (Coord (n+1))} (hs : Definable L S)
    (hsmall : ¬large (n+1) S) : Nonempty (Charts L (Coord n) S) := by
  induction n with
  | zero =>
    apply add_graphs ht hs
    exact ⟨Unit,fun _ _ => 0,fun _ => DefMap.const 0,fun _ hx => (hsmall ⟨_,hx⟩).elim⟩
  | succ n ih =>
    obtain ⟨K⟩ := ih (base_definable hs) hsmall
    apply add_graphs ht hs
    let e := append n
    let g := append (n+1)
    let f := fun i x => g (K.f i (e.symm x).1,(e.symm x).2)
    refine ⟨K.Index,f,?_,?_⟩
    · intro i
      have he := linear_map (L := L) e.symm
      exact ((he.fst.map (K.named i)).pair he.snd).map (linear_map g)
    intro x hx
    obtain ⟨i,v,hv⟩ := K.covers (g.symm x).1 hx
    refine ⟨i,e (v,(g.symm x).2),?_⟩
    dsimp only [f]
    rw [e.symm_apply_apply,hv]
    exact g.apply_symm_apply x

end Speissegger.Limits
