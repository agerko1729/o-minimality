module

public import Speissegger.Frechet.Color

@[expose] public section

/-! # Strict Fréchet cuts for continuous paths in any pseudometric space -/

noncomputable section
open Set Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Frechet

variable {Y : Type} [PseudoMetricSpace Y]

/-- A witness restricts to an increasing homeomorphism of the unit
interval, by strict monotonicity and the intermediate value theorem. -/
def Near (p q : ℝ → Y) (ε : ℝ) :=
  ∃ f : ℝ → ℝ, ContinuousOn f I ∧ StrictMonoOn f I ∧ f 0 = 0 ∧ f 1 = 1 ∧
    ∀ x ∈ I, dist (q (f x)) (p x) < ε

def bad (p q : ℝ → Y) (ε : ℝ) : Set Pair :=
  {x ∈ square | ε ≤ dist (q x.2) (p x.1)}

theorem near_iff (p q : ℝ → Y) (ε : ℝ) :
    Near p q ε ↔ ∃ f, Thread (bad p q ε) f := by
  constructor
  · rintro ⟨f,hc,hm,h₀,h₁,h⟩
    exact ⟨f,hc,hm,h₀,h₁,fun x hx he => (h _ hx).not_ge he.2⟩
  rintro ⟨f,h⟩
  exact ⟨f,h.cont,h.inc,h.initial,h.final,fun x hx =>
    lt_of_not_ge fun hn => h.avoids x hx ⟨⟨hx,h.maps hx⟩,hn⟩⟩

theorem bad_compact {p q : ℝ → Y} (hp : ContinuousOn p I) (hq : ContinuousOn q I) (ε : ℝ) :
    IsCompact (bad p q ε) := by
  have h₁ : ContinuousOn (fun x : Pair => q x.2) square :=
    hq.comp continuous_snd.continuousOn (fun _ hx => hx.2)
  have h₂ : ContinuousOn (fun x : Pair => p x.1) square :=
    hp.comp continuous_fst.continuousOn (fun _ hx => hx.1)
  have h : ContinuousOn (fun x : Pair => dist (q x.2) (p x.1)) square :=
    continuous_dist.comp_continuousOn (h₁.prodMk h₂)
  have hc : IsCompact square := isCompact_Icc.prod isCompact_Icc
  have hh := h.preimage_isClosed_of_isClosed hc.isClosed (isClosed_Ici (a := ε))
  exact hc.of_isClosed_subset hh inter_subset_left

variable {T : Set Atom} {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {D : Set A} {p q : A → ℝ → Y} {ε : A → ℝ}

/-- This formulation allows partial or relational definitions of
the free space. It suffices to know the bad-set fibres for the
parameters at which the two paths are actually defined. -/
theorem free_space (hT : Tests T) (hD : Definable T D) {S : Set (A × Pair)} (hS : Definable T S)
    (hp : ∀ a ∈ D, ContinuousOn (p a) I) (hq : ∀ a ∈ D, ContinuousOn (q a) I)
    (he : ∀ a ∈ D, sliceAt S a = bad (p a) (q a) (ε a)) :
    Definable T {a | a ∈ D ∧ Near (p a) (q a) (ε a)} := by
  have hs (a) (ha : a ∈ D) : IsCompact (sliceAt S a) ∧ sliceAt S a ⊆ square := by
    rw [he a ha]
    exact ⟨bad_compact (hp a ha) (hq a ha) _,fun _ hx => hx.1⟩
  have h := threads_definable hT hS hD hs
  convert h using 1
  ext a
  exact and_congr_right fun ha => by rw [he a ha,near_iff]

end Speissegger.Frechet
