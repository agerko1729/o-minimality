module

public import Speissegger.Subanalytic.Witness
public import Speissegger.Subanalytic.Language

@[expose] public section

/-!
# Transfer of first-order truth from the ultrafilter to the tested regions

The structural induction follows the pattern of
`DulacOmin.Interprets.bounded` under the dependency's license.
Here existential projection is justified by adjoining a variable along an order cut.
-/

noncomputable section
open Set Filter FirstOrder.Language FirstOrder.Language.Structure
open scoped Topology
namespace Speissegger.Subanalytic

set_option autoImplicit false

variable {α E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem Compatible.every {P : E × ℝ → Prop} (h : Compatible {z | P z}) :
    Compatible {x | ∀ y, P (x,y)} := by
  have he : {x | ∀ y, P (x,y)} = {x | ∃ y, (x,y) ∈ {z | P z}ᶜ}ᶜ := by ext; simp
  rw [he]
  intro X p K f hf hs
  exact Compatible.compl (Compatible.ex (Compatible.compl h)) K hf hs

theorem bounded {n : ℕ} (φ : ran.BoundedFormula α n) (v : E → α → ℝ) (xs : E → Fin n → ℝ)
    (hv : ∀ i, Respects (fun x => v x i)) (hs : ∀ i, Respects (fun x => xs x i)) :
    Compatible {x | φ.Realize (v x) (xs x)} := by
  induction φ generalizing E with
  | falsum => exact Compatible.empty
  | equal t u =>
    have hk (i) : Respects (fun x => Sum.elim (v x) (xs x) i) := by
      cases i with
      | inl i => exact hv i
      | inr i => exact hs i
    intro X p K f hf he
    exact Respects.equal (term t hk) (term u hk) K hf he
  | rel r ts =>
    have hk (i) : Respects (fun x => Sum.elim (v x) (xs x) i) := by
      cases i with
      | inl i => exact hv i
      | inr i => exact hs i
    intro X p K f hf he
    exact Compatible.preimage (relations r) (Respects.pi (fun i => term (ts i) hk)) K hf he
  | imp _ _ ia ib => exact Compatible.imp (ia v xs hv hs) (ib v xs hv hs)
  | all _ ih =>
    have k : Respects (Prod.fst : E × ℝ → E) := Respects.linear (ContinuousLinearMap.fst ℝ E ℝ)
    have hsnoc (i) : Respects (fun z : E × ℝ => Fin.snoc (α := fun _ => ℝ) (xs z.1) z.2 i) := by
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        exact Respects.linear (ContinuousLinearMap.snd ℝ E ℝ)
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact Respects.comp (hs i) k
    intro X p K f hf he
    exact Compatible.every (ih (fun z : E × ℝ => v z.1)
      (fun z => Fin.snoc (α := fun _ => ℝ) (xs z.1) z.2) (fun i => Respects.comp (hv i) k) hsnoc) K hf he

theorem definable {A : Set ℝ} {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : A.Definable ran s) : Compatible s := by
  obtain ⟨φ,rfl⟩ := Set.definable_iff_exists_formula_sum.mp hs
  simp only [Formula.Realize]
  apply bounded
  · rintro (a | i)
    · exact Respects.const (a : ℝ)
    · exact Respects.linear (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)
  · exact fun i => Fin.elim0 i

/-- Restricted analytic definability in finite-dimensional linear coordinates. -/
def Global (s : Set E) : Prop :=
  ∃ (n : ℕ) (t : Set (Fin n → ℝ)) (e : E →L[ℝ] (Fin n → ℝ)),
    (univ : Set ℝ).Definable ran t ∧ s = e ⁻¹' t

theorem Global.compatible {s : Set E} (hs : Global s) : Compatible s := by
  obtain ⟨n,t,e,h,rfl⟩ := hs
  exact Compatible.pull (definable h) e

theorem Global.definable [FiniteDimensional ℝ E] {s : Set E} (hs : Global s) :
    DulacOmin.Definable DulacOmin.sourceAtoms s := by
  obtain ⟨n,t,e,h,rfl⟩ := hs
  exact (interpreted.definable h).pull e

end Speissegger.Subanalytic
