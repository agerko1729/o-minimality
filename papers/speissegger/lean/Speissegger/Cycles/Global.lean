module

public import Speissegger.Cycles.Detection
public import Speissegger.Recovery.Universal

@[expose] public section

/-! # Global phase families with monotone passage under parameter pullback -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns
namespace Speissegger.Cycles
open Frechet

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {B : Set A} {O : Set Plane}

structure Global (V : A × Plane → Plane) : Prop where
  analytic : ∀ a, AnalyticOnNhd ℝ (field V a) univ
  named : DefMap sourceAtoms univ V
  mono : Recovery.MonotoneFamily sourceAtoms V

namespace Global
variable (h : Global V)
include h

theorem pullback {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {f : Q → A} (hf : DefMap sourceAtoms univ f) :
    Global (fun w : Q × Plane => V (f w.1,w.2)) := by
  let q := DefMap.var (T := sourceAtoms) (X := Q × Plane)
  refine ⟨fun x => h.analytic (f x),((q.fst.map hf).pair q.snd).map h.named,?_⟩
  intro E _ _ _ p D hp hD i
  exact h.mono (hp.map hf) hD i

theorem regular (a : A) : ContDiff ℝ 1 (field V a) :=
  contDiff_iff_contDiffAt.mpr fun z => (h.analytic a z (mem_univ _)).contDiffAt

theorem access (hb : Definable sourceAtoms B) (ho : Definable sourceAtoms O) : Access V B O := by
  refine ⟨⟨hb,ho,fun a _ z _ => h.analytic a z (mem_univ _),
    fun i _ hU _ => h.mono DefMap.var.fst hU i⟩,fun W hW => ?_⟩
  have hbound : PlanarBound sourceAtoms := by
    intro X _ _ _ U hU
    exact family_bound source_tests hU
  obtain ⟨n,hn⟩ := Recovery.global_subsegment_depth hbound h.analytic h.named hW
  refine ⟨n,fun a _ hc _ H _ hd η T hη h₀ h₁ => ?_⟩
  exact split_chain (h.analytic a) (subset_univ _) hη (fun _ _ => mem_univ _) (Set.disjoint_right.mp hd h₁)
    (hn a H H η 0 T 0 T hc hd hη h₀ h₁ le_rfl le_rfl hd hη)

theorem loops (hb : Definable sourceAtoms B) (ho : Definable sourceAtoms O) : LoopTests V B O := by
  have hv : Global (liftField V) := h.pullback (DefMap.var (X := A × Plane)).fst
  have ha := hv.access (def_prod hb ho) ho
  exact fun _ _ _ hg hS => loopArcs_named ha hb Subset.rfl (fun _ hz => hz.1) hg hS

theorem detection (hb : Definable sourceAtoms B) (ho : Definable sourceAtoms O) (hop : IsOpen O) :
    Detection V B O := by
  obtain ⟨K⟩ := global_sections hb ho hop h.analytic h.named
  exact Cycles.detection (h.access hb ho) hop (fun a _ => represents_global (h.regular a))
    (fun a _ => unique_global (h.regular a).locallyLipschitz) K (h.loops hb ho)

end Global
end Speissegger.Cycles
