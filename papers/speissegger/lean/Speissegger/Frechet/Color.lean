module

public import Speissegger.Frechet.Logic

@[expose] public section

/-!
# Separating a compact obstacle family

A strict graph avoids each preconnected piece entirely on one
side. The finite list of possible choices of sides is independent
of the parameters. This gives a first-order test for the existence
of the graph without parameterizing its possible moduli of continuity.
-/

noncomputable section
open Set Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Frechet

variable {T : Set Atom} {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {S : Set (A × Pair)} (K : Pieces T S)

def color (J : Set K.Index) := ⋃ i : J, K.piece i

theorem color_named (J : Set K.Index) : Definable T (color K J) := by
  let _ := K.finite
  exact Definable.finite_iUnion fun i => K.definable i

theorem color_cover (J : Set K.Index) (a : A) :
    sliceAt S a ⊆ sliceAt (color K J) a ∪ sliceAt (color K Jᶜ) a := by
  intro p hp
  obtain ⟨i,hi⟩ := (K.cover _).mp hp
  by_cases h : i ∈ J
  · exact .inl (mem_iUnion_of_mem (⟨i,h⟩ : J) hi)
  exact .inr (mem_iUnion_of_mem (⟨i,h⟩ : ↥Jᶜ) hi)

theorem Thread.below {D L : Set Pair} {f : ℝ → ℝ} (h : Thread D f)
    (hc : IsPreconnected L) (hL : L ⊆ D) (hD : D ⊆ square)
    {p z : Pair} (hp : p ∈ L) (hz : z ∈ L) (he : p.2 < f p.1) : z.2 < f z.1 := by
  by_contra! hn
  have hF : ContinuousOn (fun p : Pair => p.2-f p.1) L :=
    continuous_snd.continuousOn.sub (h.cont.comp continuous_fst.continuousOn (fun _ h => (hD (hL h)).1))
  have he' : 0 ∈ Icc (p.2-f p.1) (z.2-f z.1) := ⟨sub_nonpos.mpr he.le,sub_nonneg.mpr hn⟩
  obtain ⟨u,hu,he'⟩ := hc.intermediate_value hp hz hF he'
  exact h.uneq (hL hu) (hD (hL hu)).1 (sub_eq_zero.mp he')

theorem colors_iff (a : A) (hk : IsCompact (sliceAt S a)) (hs : sliceAt S a ⊆ square) :
    (∃ f, Thread (sliceAt S a) f) ↔
      ∃ J : Set K.Index, Fits (sliceAt (color K J) a) (sliceAt (color K Jᶜ) a) := by
  constructor
  · rintro ⟨f,h⟩
    let J := {i | ∃ p ∈ sliceAt (K.piece i) a, p.2 < f p.1}
    have hin (i) : sliceAt (K.piece i) a ⊆ sliceAt S a := fun _ hp => (K.cover _).mpr ⟨i,hp⟩
    refine ⟨J,h.fits hk hs ?_ ?_⟩
    · intro p hp
      obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      obtain ⟨z,hz,he⟩ := i.property
      exact ⟨hin _ hi,h.below (K.conn i.val a) (hin _) hs hz hi he⟩
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    have hm := hin i.val hi
    have hn : ¬ p.2 < f p.1 := fun he => i.property ⟨p,hi,he⟩
    exact ⟨hm,lt_of_le_of_ne (le_of_not_gt hn) (h.uneq hm (hs hm).1).symm⟩
  rintro ⟨J,h⟩
  exact h.thread (color_cover K J a)

/-- No regularity of the obstacle family outside the parameter
domain is needed. -/
theorem threads_definable (hT : Tests T) (hS : Definable T S) {D : Set A}
    (hD : Definable T D) (hs : ∀ a ∈ D, IsCompact (sliceAt S a) ∧ sliceAt S a ⊆ square) :
    Definable T {a | a ∈ D ∧ ∃ f, Thread (sliceAt S a) f} := by
  obtain ⟨K⟩ := pieces hT hS
  let _ := K.finite
  have hc := Definable.finite_iUnion (fun J : Set K.Index => def_fits (color_named K J) (color_named K Jᶜ))
  have he : {a | a ∈ D ∧ ∃ f, Thread (sliceAt S a) f} =
      D ∩ ⋃ J : Set K.Index, {a | Fits (sliceAt (color K J) a) (sliceAt (color K Jᶜ) a)} := by
    ext a
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iUnion]
    exact and_congr_right fun h => colors_iff K a (hs a h).1 (hs a h).2
  rw [he]
  exact hD.inter hc

end Speissegger.Frechet
