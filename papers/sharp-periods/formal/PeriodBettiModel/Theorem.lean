module

public import PeriodBettiModel.Flat
public import PeriodBettiModel.Product

@[expose] public section

/-!
# Compatibility of models with the Betti sheaf and integral lattice
-/

noncomputable section

namespace SharpPeriods.BettiModel

open Set Function CategoryTheory RelativeBetti Cycles.Transport unitInterval
open scoped Topology
set_option autoImplicit false

variable {S X Y Z : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]


variable {F : Family S X} {G : Family S Y}
namespace Model
variable (e : Model F G)
variable (k : ℕ) (h : Local.Stable F) (t : Local.Stable G)

include h t in
theorem flat_iff (U : Set S) (v : ∀ x,G.V k x) :
    F.Flat k U (fun x => e.act k x (v x)) ↔ G.Flat k U v := by
  rw [flat F k h,flat G k t]
  constructor
  · intro s x y γ a
    exact (e.act k y).injective ((e.along k h t γ 1 γ.target (v x)).symm.trans (s γ a))
  intro s x y γ a
  exact (e.along k h t γ 1 γ.target (v x)).trans (congrArg (e.act k y) (s γ a))

include h t in
theorem germs (x : S) (v : ∀ x,G.V k x) :
    (fun s => e.act k s (v s))∈F.germs k x ↔ v∈G.germs k x := by
  change (∃ U∈𝓝 x,F.Flat k U _) ↔ (∃ U∈𝓝 x,G.Flat k U _)
  simp only [e.flat_iff k h t]

end Model

structure Claims : Prop where
  models : ∀ {S X Y : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
    {F : Family S X} {G : Family S Y} (e : Model F G),
    (F.Trivializes ↔ G.Trivializes) ∧
    (∀ k s v,e.act k s v∈lattice (F.pair s) k ↔ v∈lattice (G.pair s) k) ∧
    ∀ k (h : Local.Stable F) (t : Local.Stable G),
      (∀ {s u : S} (γ : Path s u) (i : I) {x : S} (hx : γ i=x) v,
        RationalHodge.along F k h γ i hx (e.act k s v)=e.act k x (RationalHodge.along G k t γ i hx v)) ∧
      ∀ (x : S) (v : ∀ x,G.V k x),(fun s => e.act k s (v s))∈F.germs k x ↔ v∈G.germs k x

theorem verified : Claims where
  models e := ⟨⟨e.symm.trivializes,e.trivializes⟩,e.integral,
    fun k h t => ⟨fun γ i _ hx => e.along k h t γ i hx,e.germs k h t⟩⟩


end SharpPeriods.BettiModel
