module

public import Speissegger.InitialValue.Statement
public import Speissegger.InitialValue.Maximal
public import Speissegger.FamilyAnswer.Language
public import Speissegger.Answer.Language
public import Speissegger.COne.Conclusions

/-!
# Simultaneous definability of all maximal scalar solution graphs

Appending the constant velocity 1 to the given derivative preserves
definability in the input language. The two orientations of the
monotone passage relation, together with the valid diagonal, describe
the exact graph. The parameters remain free in all three pieces.
-/

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.InitialValue
open Question FamilyQuestion

set_option autoImplicit false

/-- One more real coordinate records the constant first component. -/
theorem given_velocity {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : FirstOrder.Language} [L.Structure ℝ] {D : Set E} {f : E → ℝ}
    (h : Given L (graph D f)) : Given L (graph D (velocity f)) := by
  obtain ⟨n,T,e,ht,he⟩ := h
  let b := ContinuousLinearMap.snd ℝ E Plane
  let c := (ContinuousLinearMap.fst ℝ E Plane).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp b)
  let d := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp b
  let g : (E × Plane) →L[ℝ] (Fin (n+1) → ℝ) := ContinuousLinearMap.pi
    (Fin.cases d (fun i => (ContinuousLinearMap.proj i).comp (e.comp c)))
  let S := {v : Fin (n+1) → ℝ | v ∘ Fin.succ ∈ T ∧ v 0 = 1}
  have h₁ : (univ : Set ℝ).Definable L {v : Fin 1 → ℝ | v 0 = 1} :=
    Set.Definable.singleton_of_mem L (mem_univ (1 : ℝ))
  refine ⟨n+1,S,g,(ht.preimage_comp Fin.succ).inter (h₁.preimage_comp (fun _ => 0)),?_⟩
  refine Set.ext fun ⟨z,r,s⟩ => ?_
  have hg : g (z,r,s) ∘ Fin.succ = e (z,s) := by
    funext i
    simp [g,c,b]
  have hd : g (z,r,s) 0 = r := by simp [g,d,b]
  change z ∈ D ∧ (1, f z) = (r,s) ↔ g (z,r,s) ∘ Fin.succ ∈ T ∧ g (z,r,s) 0 = 1
  rw [hg,hd,← mem_preimage,← he]
  change z ∈ D ∧ (1, f z) = (r,s) ↔ (z ∈ D ∧ f z = s) ∧ r = 1
  simp only [Prod.mk.injEq]
  exact ⟨fun ⟨h,h₀,h₁⟩ => ⟨⟨h,h₁⟩,h₀.symm⟩,fun ⟨⟨h,h₁⟩,h₀⟩ => ⟨h,h₀.symm,h₁⟩⟩

variable {A : Type} {D : Set (A × Plane)} {f : A × Plane → ℝ}

theorem forward_iff (a : A) (x y : Plane) :
    (a,x,y) ∈ Cone.mono (velocity f) D (Hilbert16.Geometry.axis true) ↔
      Dulac.Surface.Runs (velocity (fun z => f (a,z))) (fibre D a) x y := by
  change Dulac.Surface.Runs (velocity (fun z => f (a,z))) {z | (a,z) ∈ D ∧ (1:ℝ) ≠ 0} x y ↔ _
  have he : {z | (a,z) ∈ D ∧ (1:ℝ) ≠ 0} = fibre D a := by ext; simp [fibre]
  rw [he]

theorem endpoint_graph [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (hf : Given restrictedField (graph D f)) (hr : Regular D f) :
    DulacOmin.Definable sourceAtoms (endpoints D f) := by
  have hv : COne.RegularDomain D (velocity f) :=
    fun a => ⟨(hr a).1, contDiffOn_const.prodMk (hr a).2⟩
  let M := Cone.mono (velocity f) D (Hilbert16.Geometry.axis true)
  have hm : DulacOmin.Definable sourceAtoms M := by
    simpa only [univ_inter] using COne.monotone_passages (given_velocity hf).global hv .full true
  have he : endpoints D f = M ∪ ({w | (w.1,w.2.2,w.2.1) ∈ M} ∪
      {w | (w.1,w.2.1) ∈ D ∧ w.2.1 = w.2.2}) := by
    refine Set.ext fun ⟨a,x,y⟩ => ?_
    change Reaches (fibre D a) (fun z => f (a,z)) x y ↔
      (a,x,y) ∈ M ∨ (a,y,x) ∈ M ∨ x ∈ fibre D a ∧ x = y
    rw [reaches_iff, show M = _ from rfl, forward_iff, forward_iff]
  have hD : DefMap sourceAtoms D f := hf.global.definable
  let p := DefMap.var (T := sourceAtoms) (X := A × Plane × Plane)
  rw [he]
  exact hm.union (((p.fst.pair (p.snd.snd.pair p.snd.fst)).test hm).union
    (((p.fst.pair p.snd.fst).test hD.domain).inter (Returns.plane_eq p.snd.fst p.snd.snd)))

theorem families (U : Set (ℝ → ℝ)) : InitialValue.Families (expanded U) := by
  intro A _ _ _ f D hf hr
  exact ⟨names (endpoint_graph hf hr), fun a _ hx => maximal (hr a).1 (hr a).2 hx⟩

end Speissegger.InitialValue

namespace Speissegger

theorem initial_value_answer : InitialValue.Conjecture := by
  have hL : Interprets sourceAtoms (FamilyQuestion.expanded ∅) :=
    Question.interprets (by simp) (fun _ _ h => h)
  exact ⟨Named.allRelations sourceAtoms, Question.minimal hL, InitialValue.families ∅⟩

end Speissegger
