module

public import Speissegger.Recovery.Global

@[expose] public section

/-!
# Reusing a partition for repeated phase fibres

An endpoint test can add arbitrary auxiliary parameters. It suffices to
match each relevant velocity field as a function of its phase variable.
The parameter correspondence itself need not be definable.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Recovery

set_option autoImplicit false

def pullSystem (S : Scalar.System) {I : Type} (p : I → S.Index) : Scalar.System where
  Index := I
  V a := S.V (p a)
  patches q U := S.patches (p ∘ q) U

def Partition.pull {S : Scalar.System} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (H : Partition S P) {I : Type} (p : I → S.Index) : Partition (pullSystem S p) P where
  count := H.count
  set w := H.set (w.1,p w.2)
  presented := H.presented.reparam (fun w : Fin H.count × I => (w.1,p w.2))
  within i a := H.within i (p a)
  disjoint a := H.disjoint (p a)
  cover a := H.cover (p a)
  size := H.size
  value a := H.value (p a)
  chart := H.chart
  fits a := H.fits (p a)

theorem PresentedDirections.pull {S : Scalar.System} (hd : PresentedDirections S)
    {I : Type} (p : I → S.Index) : PresentedDirections (pullSystem S p) := by
  obtain ⟨G,hG,hc,he⟩ := hd
  exact ⟨G ∘ p,hG.reparam p,fun a => hc (p a),fun a => he (p a)⟩

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {K : Set (A × Plane)}

theorem global_square_match (S : Scalar.System)
    (h : ∀ U : Scene.Generic S.Index, Scalar.covered S U)
    (hdir : PresentedDirections S) (hv : DefMap sourceAtoms univ V)
    (ha : ∀ a, AnalyticOnNhd ℝ (fun z => V (a,z)) univ)
    (hk : Definable sourceAtoms K) (hsub : K ⊆ {z | z.2 ∈ Metric.ball 0 1})
    (hi : ∀ a z, (a,z) ∈ K → (V (a,z)).1 ≠ 0 → ∃ b, (fun y => V (a,y)) = S.V b) :
    Definable sourceAtoms (Cone.mono V K (ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
  let I := {w : A × S.Index // (fun y => V (w.1,y)) = S.V w.2}
  let p := fun i : I => i.val.2
  let q := fun i : I => i.val.1
  have hf : Monotone.FamilyComponents sourceAtoms := by
    intro X _ _ _ F hF
    exact family_components source_tests hF
  have hd : Monotone.DifferentiableChoice sourceAtoms := by
    intro X _ _ _ F hF hf
    exact differentiable_choice source_tests hF hf
  have hc : ComponentTheorem sourceAtoms := component_theorem source_tests
  obtain ⟨P,H,hH⟩ := written_partition S (fun U =>
    h U (defAtoms sourceAtoms) (supply_definable source_supply))
  have hq (a : A) (z : Plane) (hz : (a,z) ∈ K) (hn : (V (a,z)).1 ≠ 0) :
      ∃ i, q i = a := by
    obtain ⟨b,hb⟩ := hi a z hz hn
    exact ⟨⟨(a,b),hb⟩,rfl⟩
  obtain ⟨D,hD⟩ := partition_covers hc hv ha (H.pull p) hH (hdir.pull p) q
    (fun i => i.property) hsub hq
  exact Monotone.runs_definable D _ K hv ha hk hf hd hc hD

end Speissegger.Recovery
