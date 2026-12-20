module

public import PeriodGeometricIntegrals.Paths

@[expose] public section

/-!
# The projected scalar graph of an explicit diagram
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.GeometricIntegrals

open SharpLN.LN SharpLN.Filtration Stokes.Description Volumes GeometricScalar Boxes
variable {b a : ℕ} (Q : Hartshorne.Presentation a)

def output : Fin (1+1) → ℂ →L[ℝ] ℝ :=
  Fin.append (fun _ : Fin 1 => Complex.reCLM) (fun _ : Fin 1 => Complex.imCLM)

theorem output_eq (w : ℂ) : (fun i => output i w) = scalar w := by
  funext i
  cases i using Fin.addCases with
  | left i => simp only [output,scalar,Grid.split,Fin.append_left]; rfl
  | right i => simp only [output,scalar,Grid.split,Fin.append_right]; rfl

variable {U : Set (RealSpace (b+a))} {f : RealSpace b → ℂ}

theorem diagram_graph (hu : Described (· ∈ U)) (hf : Q.pairing.Continuation U (fun _ => ()) (f ∘ initial))
    (hv : ∀ z ∈ U, suffix z ∈ Q.used) {d : ℕ} (hd : ∀ N, d ≤ N → Q.Bounded N) :
    ∃ (N : ℕ) (T : Diagram.Branch b a 2 N 0), Hartshorne.Given T ∧
      T.graph = Cycles.mapGraph (initial '' U) (scalar ∘ f) := by
  obtain ⟨_,s,hs,_⟩ := hu
  let N := max (b+a+2) d
  let T : Diagram.Branch b a 2 N 0 := {
    dimension := le_max_left .., coordinates := le_rfl, Label := Unit, label := fun _ => (),
    domain := U, tests := s, cuts := LocalPeriods.Determines.cuts (fun x y h => ⟨hs x y h,fun _ => rfl⟩),
    pairing := Q.pairing, out := output, scalar := f ∘ initial, continued := hf }
  refine ⟨N,T,⟨Q,hd N (le_max_right ..),rfl,hv⟩,?_⟩
  have e (x) : T.value x = scalar (f (initial x)) := output_eq _
  ext z
  change (∃ t, Fin.append (initial z) t ∈ U ∧ suffix z = T.value (Fin.append (initial z) t)) ↔
    initial z ∈ initial '' U ∧ suffix z = scalar (f (initial z))
  simp only [e,initial_append]
  constructor
  · rintro ⟨v,h,he⟩
    exact ⟨⟨_,h,initial_append ..⟩,he⟩
  · rintro ⟨⟨x,hx,h⟩,he⟩
    refine ⟨suffix x,?_,he⟩
    rw [← h,Boxes.append_split]
    exact hx

end SharpPeriods.GeometricIntegrals
