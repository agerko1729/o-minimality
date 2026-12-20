module

public import PeriodRelativeBettiStack.Links
public import PeriodDiagramHomology.Continuations

@[expose] public section

/-!
# Naturality of total homology under weighted augmentation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Stack

open scoped BigOperators

open Diagram.System
namespace Aligned

variable {G : Diagram.Shape} {N : ℕ} {S R : Diagram.System G} {T U : Diagram.System (shape G N)}
  {g : ∀ j, C(T.X j,S.X (slot G N j).1)} {r : ∀ j, C(U.X j,R.X (slot G N j).1)} (h : Aligned R U r)
  (k : ℕ)

include h

theorem cycles {x : U.Total} (hx : x ∈ U.cycles k) : project R U r x ∈ R.cycles k := by
  refine ⟨project_grade R U r hx.1,?_⟩
  change R.diff _ = 0
  rw [← h.diff,show U.diff x = 0 from hx.2,map_zero]

theorem bounds {x : U.Total} (hx : x ∈ U.boundaries k) : project R U r x ∈ R.boundaries k := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact ⟨_,project_grade R U r hz,(h.diff _).symm⟩

def send : U.cycles k →ₗ[ℂ] R.cycles k := (project R U r).restrict fun _ hx => h.cycles k hx

def lin : U.Betti k →ₗ[ℂ] R.Betti k :=
  Classes.lift ℂ U.Total (U.cycles k) (U.boundaries k) ((R.classOf k).comp (h.send k))
    (fun _ hz => (R.class_zero k).mpr (h.bounds k hz))

variable {k} (p : Computes S T g k) (l : T.Morphism U) (u : S.Morphism R)
  (he : ∀ j x, u.map (slot G N j).1 (g j x) = r j (l.map j x))
include he

theorem natural (x : T.Betti k) : h.lin k (l.betti k x) = u.betti k (p.equiv x) := by
  obtain ⟨z,rfl⟩ := Classes.onto ℂ T.Total (T.cycles k) (T.boundaries k) x
  exact congrArg (R.classOf k) (Subtype.ext (Stack.natural l u he z.val).symm)

include p in
theorem injective (hl : Function.Surjective (l.betti k)) (hu : Function.Injective (u.betti k)) :
    Function.Injective (h.lin k) := by
  rintro x y e
  obtain ⟨a,rfl⟩ := hl x
  obtain ⟨b,rfl⟩ := hl y
  have t := (natural h p l u he a).symm.trans (e.trans (natural h p l u he b))
  rw [p.equiv.injective (hu t)]

end Aligned

end SharpPeriods.Hyperdescent.Stack
