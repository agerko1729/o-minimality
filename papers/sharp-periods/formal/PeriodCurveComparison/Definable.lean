module

public import PeriodCurveComparison.Plane
public import PeriodCommon

@[expose] public section

/-!
# Definability of every entire solution on the punctured line
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

open SharpLN.LN MvPolynomial
open Stokes.Description (Described Poly)
variable {s : Finset ℂ} {r : ℕ}
variable {U : Set ℂ} {A : ℂ → Mat r} {z : ℂ} {y : ℂ → Vector r}

open Converse Boxes

def Graph (s : Finset ℂ) (f : ℂ → ℂ) : Set (RealSpace 4) :=
  valueGraph (domain s) (fun x => plane (f (number x)))

theorem Nilpotent.graph (h : Nilpotent s A) (hy : Column A (line s) y) (i : Fin r) :
    Def Leaves (Graph s fun z => y z i) := by
  obtain ⟨P,C,hP,he,hA,⟨N⟩⟩ := h.principal
  let B := system (open_line s) h.hol
  have hw : Continuation.Uniform B P := Continuation.principal (Horizontal.Principal.cover_of_nil hP hA N)
  let t := input s
  let Q := pick i
  let u := AlgebraicChart.baseMap t.map
  have hu (x) (hx : x ∈ t.source) : u x 0 ∈ line s := by rw [show u x 0 = _ from coord s x]; exact hx
  obtain ⟨J,hJ⟩ := hw 2 _ _ 1 0
  have hg := hJ t (fun x hx => (he _).mpr (hu x hx)) Q _
    (fun _ _ _ => by simp [Horizontal.Pairing.den,Q,pick]) (hy.paired (open_line s) h.hol Q hu)
  have hf : Q.value (fun x => y (u x 0)) = fun x => plane (y (number x) i) := by
    funext x
    change Grid.split ((pick i).pair x (y (u x 0))) = _
    rw [pick_eq,show u x 0 = number x from coord s x]
  rw [hf] at hg
  exact (Language.definable_iff _).mpr ⟨_,_,hg⟩

def fiber (s : Finset ℂ) (f : ℂ → ℂ) (c : ℂ) := {z | z ∈ line s ∧ f z = c}

theorem level {f : ℂ → ℂ} (h : Def Leaves (Graph s f)) (c : ℂ) :
    Def Leaves (number ⁻¹' fiber s f c) := by
  let x : RealSpace 4 → RealSpace 2 := fun z => z ∘ Fin.natAdd 2
  let u : RealSpace 4 → RealSpace 2 := fun z => z ∘ Fin.castAdd 2
  have he : Described (fun z => u z = plane c) := Stokes.Description.Tuple.eqv
    (fun i => Poly.var _) (fun i => Poly.const (plane c i))
  have hd := (h.inter (Def.signs Leaves he.choose_spec)).image_comp (Fin.natAdd 2 : Fin 2 → Fin 4)
  have eqn : x '' (Graph s f ∩ {z | u z = plane c}) = number ⁻¹' fiber s f c := by
    ext t
    constructor
    · rintro ⟨z,⟨⟨hz,hu⟩,he⟩,rfl⟩
      exact ⟨hz,plane_inj (hu.symm.trans he)⟩
    · rintro ⟨ht,he⟩
      let a := Fin.append (plane c) t
      have hx : x a = t := funext fun _ => Fin.append_right _ _ _
      have hu : u a = plane c := funext fun _ => Fin.append_left _ _ _
      refine ⟨a,⟨?_,hu⟩,hx⟩
      change number (x a) ∈ line s ∧ u a = plane (f (number (x a)))
      rw [hx,hu,he]
      exact ⟨ht,rfl⟩
  rw [← eqn]
  exact hd

end SharpPeriods.CurveComparison
