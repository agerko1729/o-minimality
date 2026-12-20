module

public import PeriodBettiModel.Path

@[expose] public section

/-!
# Cohomology transport commutes with a joint geometric comparison
-/

noncomputable section

namespace SharpPeriods.BettiModel

open Set Function CategoryTheory RelativeBetti Cycles.Transport unitInterval
open scoped Topology
set_option autoImplicit false

variable {S X Y Z : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]


theorem extends_over (F : Family S X) (k : ℕ) (h : Local.Stable F) {s t : S}
    (γ : Path s t) (i : I) {x : S} (hx : γ i=x) :
    Surjective (RelativeBetti.pull k (Monodromy.entry F γ i hx)) := by
  have p := Local.faithful F k γ h i hx
  rw [Monodromy.entering] at p
  exact LinearMap.dualMap_surjective_of_injective p

theorem compound {A B C : TopPair.{0}} (f : A ⟶ B) (g : B ⟶ C) (k : ℕ) (v : Cohomology C k) :
    RelativeBetti.pull k (f ≫ g) v=RelativeBetti.pull k f (RelativeBetti.pull k g v) := by
  unfold RelativeBetti.pull
  rw [Functor.map_comp]
  rfl

variable {F : Family S X} {G : Family S Y}
namespace Model
variable (e : Model F G)
variable (k : ℕ) (h : Local.Stable F) (l : Local.Stable G) {s t : S} (γ : Path s t)
  (i : I) {x : S} (hx : γ i=x)

theorem entry (a : Cohomology (G.bundle.pull γ) k) :
    e.act k x (RelativeBetti.pull k (Monodromy.entry G γ i hx) a)=
      RelativeBetti.pull k (Monodromy.entry F γ i hx) (RelativeBetti.pull k (e.morphism γ) a) := by
  rw [pull,← compound,← compound,square]

theorem along (v : G.V k s) :
    RationalHodge.along F k h γ i hx (e.act k s v)=
      e.act k x (RationalHodge.along G k l γ i hx v) := by
  obtain ⟨a,rfl⟩ := extends_over G k l γ 0 γ.source v
  rw [entry,Monodromy.pathwise,Monodromy.pathwise,entry]

end Model


end SharpPeriods.BettiModel
