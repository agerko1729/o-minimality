module

public import Speissegger.Question
public import DulacOmin.Theorems

/-! # Interpretation of the independent language -/

@[expose] public section
noncomputable section
open Set Filter Function Topology Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Question


variable {U : Set (ℝ → ℝ)} {P : Predicates}

theorem interprets (hU : ∀ f ∈ U, DefMap sourceAtoms univ f)
    (hP : ∀ k S, S ∈ P k → Definable sourceAtoms S) :
    Interprets sourceAtoms (language U P) := by
  have p {n} (i : Fin n) : DefMap sourceAtoms univ (fun x : Fin n → ℝ => x i) :=
    DefMap.linear (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)
  constructor
  · intro n f
    change DefMap sourceAtoms univ (value f)
    cases f with
    | constant a => exact DefMap.const a
    | add => exact (p 0).add (p 1)
    | multiply => exact (p 0).smul (p 1)
    | negate => exact ((DefMap.const (0:ℝ)).sub (p 0)).congr (fun _ _ => zero_sub _)
    | exponential => exact (p 0).map (expandsRanExp sourceAtoms).2.2.2.2.1
    | restricted a b f hf => exact (expandsRanExp sourceAtoms).2.2.2.2.2 _ a b f hf
    | unary f hf => exact (p 0).map (hU f hf)
  intro n r
  change Definable sourceAtoms {x | holds r x}
  cases r with
  | less => exact (p 0).less (p 1)
  | named S hS => exact hP _ S hS

theorem minimal {L : FirstOrder.Language} [L.Structure ℝ] (h : Interprets sourceAtoms L) :
    OMinimal L := by
  intro A S hS
  obtain ⟨n,q,he⟩ := h.unary source_oMinimal hS
  refine ⟨n,fun i => (q i).carrier,he,fun i => ?_⟩
  change PointOrInterval (q i).carrier
  cases q i with
  | point a => exact .inl ⟨a,rfl⟩
  | bounded a b => exact .inr (.inl ⟨a,b,rfl⟩)
  | leftRay b => exact .inr (.inr (.inl ⟨b,rfl⟩))
  | rightRay a => exact .inr (.inr (.inr (.inl ⟨a,rfl⟩)))
  | whole => exact .inr (.inr (.inr (.inr rfl)))

end Speissegger.Question
