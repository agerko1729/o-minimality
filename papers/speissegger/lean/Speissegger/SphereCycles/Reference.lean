module

public import Speissegger.SphereCycles.Charts
public import Speissegger.SphereCycles.Pairs

@[expose] public section

/-! # Moving references on the sphere and a finite family of common charts -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.SphereCycles
open Sphere

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Set A} {V : A × Space → Space} {g : A → ℝ → Space} {a : A} {n : Space}

structure Reference (B : Set A) (g : A → ℝ → Space) : Prop where
  named : DefMap sourceAtoms (B ×ˢ Icc 0 1) (fun v => g v.1 v.2)
  cont : ∀ a ∈ B, ContinuousOn (g a) (Icc 0 1)
  surface : ∀ a ∈ B, MapsTo (g a) (Icc 0 1) globe

def trace (B : Set A) (g : A → ℝ → Space) := {w : A × Space | w.1 ∈ B ∧ w.2 ∈ g w.1 '' Icc 0 1}
def domain (B : Set A) (g : A → ℝ → Space) (n : Space) := {a ∈ B | (a,pole n) ∉ trace B g}

namespace Reference
variable (h : Reference B g)
include h

theorem path (ha : a ∈ B) : DefMap sourceAtoms (Icc 0 1) (g a) := by
  have hi := Frechet.def_interval (DefMap.var (T := sourceAtoms) (X := ℝ))
  exact h.named.comp (((DefMap.const a).pair DefMap.var).restrict hi (subset_univ _)) (fun _ hx => ⟨ha,hx⟩)

theorem image : Definable sourceAtoms (trace B g) := by
  let q := DefMap.var (T := sourceAtoms) (X := (A × Space) × ℝ)
  have hh := (((q.fst.fst.pair q.snd).pair q.fst.snd).test h.named.graph).ex
  convert hh using 1
  exact Set.ext fun ⟨_,_⟩ => ⟨fun ⟨ha,t,ht,he⟩ => ⟨t,⟨ha,ht⟩,he⟩,fun ⟨t,⟨ha,ht⟩,he⟩ => ⟨ha,t,ht,he⟩⟩

theorem known (hb : Definable sourceAtoms B) (n : Space) : Definable sourceAtoms (domain B g n) :=
  hb.inter ((DefMap.var.pair (DefMap.const (pole n))).test h.image).compl

theorem visible (ha : a ∈ domain B g n) : MapsTo (g a) (Icc 0 1) (Sphere.visible n) :=
  fun t ht => ⟨h.surface a ha.1 ht,fun hk => ha.2 ⟨ha.1,t,ht,hk⟩⟩

theorem in_chart (hb : Definable sourceAtoms B) (hn : n ∈ globe) :
    Frechet.Reference (domain B g n) (fun a => read n ∘ g a) := by
  have hk := Frechet.def_prod (h.known hb n) (Frechet.def_interval (DefMap.var (T := sourceAtoms) (X := ℝ)))
  have hp := h.named.restrict hk (fun _ hz => ⟨hz.1.1,hz.2⟩)
  exact ⟨(read_named n).comp hp (fun _ _ => mem_univ _),fun a ha => read_cont hn (h.visible ha) (h.cont a ha.1)⟩

theorem frames (hV : System V B) :
    ∃ F : Finset Space, (↑F : Set Space) ⊆ globe ∧ ∀ a ∈ B, ∀ C, Orbit (field V a) C →
      ∃ n ∈ F, pole n ∉ C ∧ a ∈ domain B g n := by
  obtain ⟨F,hF,hf⟩ := hV.fixed_frames h.image
  refine ⟨F,hF,fun a ha C hc => ?_⟩
  have he : sliceAt (trace B g) a = g a '' Icc 0 1 := Set.ext fun _ => ⟨And.right,fun hk => ⟨ha,hk⟩⟩
  have ht : Thin (sliceAt (trace B g) a) := by rw [he]; exact curve_thin source_tests (h.path ha)
  obtain ⟨n,hn,hm⟩ := hf a ha ht C hc
  exact ⟨n,hn,fun hz => hm (.inl hz),ha,fun hz => hm (.inr hz)⟩

end Reference
end Speissegger.SphereCycles
