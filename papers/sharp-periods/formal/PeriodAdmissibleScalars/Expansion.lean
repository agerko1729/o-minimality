module

public import PeriodAdmissibleScalars.Intertwiner

@[expose] public section

/-!
# Descent and extension of a kernel lift test
-/

noncomputable section

namespace SharpPeriods.AdmissibleScalars

open Set Function AdmissibleWeights
open RelativeMonodromy (Relative)

variable {K V L Z : Type} [Field K] [Field L]
  [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module L Z]
  {l : ℕ} {N : Module.End K V} {A : Module.End L Z}
  {W : Fin (l+1) → Submodule K V} {U : Fin (l+1) → Submodule L Z}


def extend (f : V →+ Z) (X : Submodule K V) : Submodule L Z := Submodule.span L (f '' (X : Set V))

structure Expansion (N : Module.End K V) (A : Module.End L Z)
    (W : Fin (l+1) → Submodule K V) (U : Fin (l+1) → Submodule L Z) (f : V →+ Z) : Prop where
  forward : Respects N A W U f
  retract : ∃ g : Z →+ V, Respects A N U W g ∧ LeftInverse g f
  spans : ∀ (z : Z) (X : Submodule L Z), (∀ g : Z →+ V,Respects A N U W g → f (g z) ∈ X) → z ∈ X

namespace Expansion

variable {f : V →+ Z} (h : Expansion N A W U f) (c : Fin l → ℤ)
include h

theorem test (i : Fin l) (r : ℕ) :
    Obstruction N W c i r ↔ Obstruction A U c i r := by
  constructor
  · intro t z hz
    apply h.spans z
    intro g hg
    exact h.forward.right c i r (t (hg.left i r hz))
  intro t v hv
  obtain ⟨g,hg,e⟩ := h.retract
  rw [← e v]
  exact hg.right c i r (t (h.forward.left i r hv))

theorem passes (n : ℕ) : Passes N W c n ↔ Passes A U c n :=
  ⟨fun t i r a b => (h.test c i r).mp (t i r a b),
   fun t i r a b => (h.test c i r).mpr (t i r a b)⟩

theorem subspaces (X : Submodule K V) (Y : Submodule L Z)
    (u : MapsTo f X Y) (d : ∀ g,Respects A N U W g → MapsTo g Y X) :
    Y=extend f X ∧ ∀ v,f v ∈ Y ↔ v ∈ X := by
  refine ⟨le_antisymm ?_ (Submodule.span_le.mpr (Set.image_subset_iff.mpr u)),?_⟩
  · intro z hz
    apply h.spans z
    exact fun g hg => Submodule.subset_span ⟨g z,d g hg hz,rfl⟩
  obtain ⟨g,hg,e⟩ := h.retract
  exact fun v => ⟨fun hv => (e v) ▸ d g hg hv,fun hv => u hv⟩

theorem stage (j : Fin (l+1)) (k : ℤ) :
    tower A U c j k=extend f (tower N W c j k) ∧
    ∀ v,f v ∈ tower A U c j k ↔ v ∈ tower N W c j k :=
  h.subspaces _ _ (h.forward.stages c j k) fun _ hg => hg.stages c j k

end Expansion


end SharpPeriods.AdmissibleScalars
