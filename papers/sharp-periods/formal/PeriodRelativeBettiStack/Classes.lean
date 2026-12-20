module

public import PeriodRelativeBettiStack.Project
public import PeriodDiagramHomology.Compare

@[expose] public section

/-!
# The induced linear equivalence of total Betti classes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Stack

open scoped BigOperators

open Diagram.System

namespace Computes
variable {G : Diagram.Shape} {N : ℕ} {S : Diagram.System G} {T : Diagram.System (shape G N)}
  {g : ∀ j, C(T.X j,S.X (slot G N j).1)} {k : ℕ} (h : Computes S T g k)

def send : T.cycles k →ₗ[ℂ] S.cycles k := (project S T g).restrict fun _ hz => h.cycles hz

def lin : T.Betti k →ₗ[ℂ] S.Betti k :=
  Classes.lift ℂ T.Total (T.cycles k) (T.boundaries k) ((S.classOf k).comp h.send)
    (fun _ hz => (S.class_zero k).mpr (h.bounds hz))

theorem lin_apply (z : T.cycles k) : h.lin (T.classOf k z) = S.classOf k (h.send z) := rfl

theorem injective : Function.Injective h.lin := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  obtain ⟨z,rfl⟩ := Classes.onto ℂ T.Total (T.cycles k) (T.boundaries k) c
  exact (T.class_zero k).mpr (h.kernel z.property ((S.class_zero k).mp hc))

theorem surjective : Function.Surjective h.lin := by
  intro c
  obtain ⟨z,rfl⟩ := Classes.onto ℂ S.Total (S.cycles k) (S.boundaries k) c
  obtain ⟨w,hw,he⟩ := h.onto z.property
  exact ⟨T.classOf k ⟨w,hw⟩,(S.same_class k).mpr he.symm⟩

def equiv : T.Betti k ≃ₗ[ℂ] S.Betti k := LinearEquiv.ofBijective h.lin ⟨h.injective,h.surjective⟩

theorem classOf (z : T.cycles k) :
    h.equiv (T.classOf k z) = S.classOf k ⟨project S T g z.val,h.cycles z.property⟩ := rfl

end Computes

end SharpPeriods.Hyperdescent.Stack
