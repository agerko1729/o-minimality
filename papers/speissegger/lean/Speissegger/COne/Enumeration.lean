module

public import Speissegger.COne.Slices

@[expose] public section

/-!
# Finite height sets

Apply the preconnected fibre cover with the horizontal coordinate
as an additional parameter. The pieces of a finite fibre are
singletons or empty. We extend the partial functions by zero
and retain their domains separately.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.COne

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {L : Set Atom} {U : Set (A × ℝ)} {S : Set (A × Plane)}

theorem finite_bound (ht : Tests L) (hu : Definable L U) (hf : ∀ a, (sliceAt U a).Finite) :
    ∃ n : ℕ, ∀ a, (sliceAt U a).encard ≤ n := by
  obtain ⟨n,hn⟩ := family_bound ht hu
  refine ⟨n,fun a => ?_⟩
  let V := sliceAt U a
  have hi : InjOn (connectedComponentIn V) V := by
    intro x hx y hy he
    exact (hf a).countable.isTotallyDisconnected _ (connectedComponentIn_subset V x)
      isPreconnected_connectedComponentIn (mem_connectedComponentIn hx) (he.symm ▸ mem_connectedComponentIn hy)
  change V.encard ≤ n
  rw [← hi.encard_image]
  exact hn a

theorem finite_of_empty_int (ht : Tests L) {S : Set ℝ} (hs : Definable L S)
    (he : interior S = ∅) : S.Finite := (oMinimal ht S hs).finite_of_interior_eq_empty he

theorem finite_rim (ht : Tests L) (hu : Definable L U) (a : A) :
    (sliceAt U a \ interior (sliceAt U a)).Finite := by
  have hd : Definable L (sliceAt U a \ interior (sliceAt U a)) :=
    (slice_definable hu a).inter (slice_definable (interior_definable hu) a).compl
  apply finite_of_empty_int ht hd
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact (interior_subset hx).2 (interior_mono sdiff_subset hx)

theorem function_of_unique (hu : Definable L U) (hf : ∀ a, (sliceAt U a).Subsingleton) :
    ∃ f : A → ℝ, DefMap L univ f ∧ ∀ a x, (a,x) ∈ U → f a = x := by
  classical
  let f := fun a => if h : ∃ x, (a,x) ∈ U then h.choose else 0
  have h (a x) (hx : (a,x) ∈ U) : f a = x := by
    have he : ∃ x, (a,x) ∈ U := ⟨x,hx⟩
    rw [show f a = he.choose from dite_eq_left he]
    exact hf a he.choose_spec hx
  refine ⟨f,?_,h⟩
  have he : graphOn univ f = U ∪ {w : A × ℝ | (¬∃ x, (w.1,x) ∈ U) ∧ w.2 = 0} := by
    ext ⟨a,x⟩
    simp only [DulacOmin.graphOn,mem_union,mem_ofPred_eq,mem_univ,true_and]
    constructor
    · rintro rfl
      by_cases ha : ∃ x, (a,x) ∈ U
      · exact .inl (show (a,f a) ∈ U from (h _ _ ha.choose_spec).symm ▸ ha.choose_spec)
      exact .inr ⟨ha,dite_eq_right ha⟩
    rintro (hx | ⟨ha,rfl⟩)
    · exact h _ _ hx
    exact dite_eq_right ha
  rw [DefMap,he]
  let p := DefMap.var (T := L) (X := A × ℝ)
  have hU : Definable L {w : A × ℝ | w ∈ U} := hu
  exact hu.union ((p.fst.test hU.ex).compl.inter (p.snd.test .origin))

def heights (S : Set (A × Plane)) : Set ((A × ℝ) × ℝ) :=
  {w | (w.1.1,w.1.2,w.2) ∈ S}

theorem heights_definable (hS : Definable L S) : Definable L (heights S) := by
  let p := DefMap.var (T := L) (X := (A × ℝ) × ℝ)
  exact (p.fst.fst.pair (p.fst.snd.pair p.snd)).test hS

structure Enumeration (L : Set Atom) (S : Set (A × Plane)) where
  Index : Type
  [finite : Finite Index]
  y : Index → A × ℝ → ℝ
  defined : ∀ i, DefMap L univ (y i)
  covers : ∀ a x z, (a,x,z) ∈ S → ∃ i, y i (a,x) = z

attribute [instance] Enumeration.finite

theorem enumeration (ht : Tests L) (hS : Definable L S)
    (hf : ∀ p, (sliceAt (heights S) p).Finite) : Nonempty (Enumeration L S) := by
  classical
  obtain ⟨K⟩ := pieces ht (heights_definable hS)
  let _ := K.finite
  have hi (i : K.Index) (p : A × ℝ) : (sliceAt (K.piece i) p).Subsingleton :=
    (hf p).countable.isTotallyDisconnected _ (fun _ hx => (K.cover _).mpr ⟨i,hx⟩) (K.conn i p)
  choose f hd he using fun i => function_of_unique (K.definable i) (hi i)
  refine ⟨⟨K.Index,f,hd,fun a x z hz => ?_⟩⟩
  obtain ⟨i,hi'⟩ := (K.cover ((a,x),z)).mp hz
  exact ⟨i,he i _ _ hi'⟩

end Speissegger.COne
