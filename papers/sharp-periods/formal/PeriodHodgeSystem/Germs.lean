module

public import PeriodHodgeSystem.Cover

@[expose] public section

/-!
# Local flat sections and lifted bases
-/

noncomputable section

open Set Filter Matrix Module SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Hodge

variable {X : Type*} [TopologicalSpace X] {V : X → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] {l r : ℕ} {M : Mat r}

/-- A germ of a local section can be represented by an arbitrary
extension to all points. The value outside its neighborhood is immaterial. -/
abbrev Germs (V : X → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] :=
  X → Submodule ℂ (∀ x, V x)

/-- Each section of the frame is locally the pullback of a flat section. -/
def CoverFrame.Flat (Y : CoverFrame V M) (A : Germs V) : Prop :=
  ∀ z ∈ upper, ∀ v, ∃ s ∈ A (Y.p z), ∀ᶠ w in 𝓝 z, Y.b w v = s (Y.p w)

def Parallel (A : Germs V) (f : ∀ x, V x → Prop) : Prop :=
  ∀ x, ∀ s ∈ A x, ∀ᶠ y in 𝓝 x, f y (s y) ↔ f x (s x)

namespace CoverFrame

variable {Y : CoverFrame V M} {A : Germs V} (ha : Y.Flat A)

include ha

theorem Flat.parallel {f : ∀ x, V x → Prop} (hc : ∀ z ∈ upper, ContinuousAt Y.p z)
    (hf : Parallel A f) : Y.parallel f := by
  intro z hz v
  obtain ⟨s, hs, he⟩ := ha _ hz v
  filter_upwards [he, (hc _ hz).eventually (hf _ s hs)] with t ht h
  rwa [ht, he.self_of_nhds]

omit [TopologicalSpace X] in
/-- A finite set of flat lifts has a common neighborhood. This
simultaneously handles all linear combinations of the lifted vectors. -/
theorem Flat.lifts {z : ℂ} (hz : z ∈ upper) {d : ℕ} (s : Vec d →ₗ[ℂ] Vec r) :
    ∃ B : Vec d →ₗ[ℂ] (∀ x, V x), (∀ v, B v ∈ A (Y.p z)) ∧
      (∀ᶠ w in 𝓝 z, ∀ v, B v (Y.p w) = Y.b w (s v)) := by
  classical
  let e := Pi.basisFun ℂ (Fin d)
  choose t ht he using fun i => ha z hz (s (e i))
  let B := e.constr ℂ (fun i => (⟨t i, ht i⟩ : A (Y.p z)))
  let C := (A (Y.p z)).subtype.comp B
  refine ⟨C, fun v => (B v).property, ?_⟩
  filter_upwards [eventually_all.mpr he] with w hw v
  have h : (LinearMap.proj (Y.p w)).comp C = (Y.b w).toLinearMap.comp s := by
    apply e.ext
    intro i
    change (B (e i)).val _ = Y.b w (s (e i))
    rw [show B (e i) = ⟨t i, ht i⟩ from e.constr_basis _ _ i]
    exact (hw i).symm
  exact LinearMap.congr_fun h v

end CoverFrame

theorem HolomorphicStep.congr {d j : ℕ} {S T : ℕ → ℂ → Vec d → Prop} {z : ℂ}
    (h : HolomorphicStep S j z) (he : ∀ᶠ w in 𝓝 z, ∀ k v, S k w v ↔ T k w v) :
    HolomorphicStep T j z := by
  obtain ⟨R, hr, hs, hd⟩ := h
  refine ⟨R, hr, ?_, fun v => (he.self_of_nhds _ _).mp (hd v)⟩
  filter_upwards [hs, he] with w hw h
  exact ⟨hw.1, fun v => (hw.2 v).trans (h _ v)⟩

end SharpPeriods.Hodge
