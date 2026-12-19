module

public import PeriodCech.Continuation
public import PeriodDiagramAtlas.AtlasInput

@[expose] public section

/-!
# The period bound for ordinary classes with a computed Čech presentation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN SharpLN.Filtration Boxes Volumes

variable {a b m N j r p : ℕ} {Z : Branch b a m N r}

/-- Only the semialgebraic chart data are priced. The cover
comparison and transport introduce no additional degree. -/
def Given (j : ℕ) : DataClass := fun {_ a _ N _} Z =>
  ∃ V : Values a Z.Space, Z.pairing = V.ordinary ∧
    (∀ y ∈ Z.domain, suffix y ∈ V.used) ∧ ∃ T : Diagram.Charted.Input V.total N j,
      ∀ t ∈ V.used, T.Computes t

theorem Given.diagram (h : Given j Z) :
    ∃ Y : Diagram.Branch b a m N r, Diagram.Charted.Admits j Y ∧ Y.graph = Z.graph ∧ Y.degree = Z.degree := by
  obtain ⟨V,he,hU,T,hT⟩ := h
  exact ⟨asDiagram Z V he hU,⟨T,fun y hy => hT _ (hU y hy)⟩,rfl,rfl⟩

theorem Given.definable (h : Given j Z) {L : Assignment} (hL : Converse.Integrals L) : Converse.Def L Z.graph := by
  obtain ⟨Y,hY,he,_⟩ := h.diagram
  rw [← he]
  exact hY.definable hL

theorem included {L : Assignment} (hL : Converse.Integrals L) (j : ℕ) (K : ℕ → ℕ) :
    Converse.Included (Periods (Given j) K) L :=
  Converse.periods_included K (fun _ _ _ _ _ _ h => h.definable hL)

attribute [local irreducible] Counts.upper periodFormat

theorem Given.price (h : Given j Z) (hp : IntegralBound (Counts.upper p))
    {v : ℕ} (hv : Counts.upper (j+329+p) N ≤ v) : Z.Price v := by
  obtain ⟨Y,hY,hg,hd⟩ := h.diagram
  have he := (hY.cost hp).widen hv
  rwa [Diagram.Branch.Price,hg,hd] at he

theorem conclusion_of {K : ℕ → ℕ} (hp : IntegralBound (Counts.upper p))
    (hK : Primrec K) (hM : Monotone K) (he : ∀ n, Counts.upper (j+329+p) n ≤ K n) :
    Conclusion (Given j) K := by
  refine conclusion hK hM (fun n => ?_) (fun _ _ _ _ _ _ h => h.price hp (he _))
  exact (by omega : n+1 ≤ 2^20+n) |>.trans ((Counts.initial _ n).trans (he n))

theorem conclusion_small (hp : IntegralBound (Counts.upper p)) (j : ℕ) :
    Conclusion (Given j) (Counts.upper (j+329+p)) :=
  conclusion_of hp (Counts.upper_pr _) (Counts.upper_mono _) (fun _ => le_rfl)

theorem periods (hp : IntegralBound (Counts.upper 252)) (hj : j+581 ≤ 2^20) :
    Conclusion (Given j) periodFormat :=
  conclusion_of hp periodFormat_primrec periodFormat_mono (fun n => Counts.budget (by omega : j+329+252 ≤ 2^20+n))
end SharpPeriods.Cech
