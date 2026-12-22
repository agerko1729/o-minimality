/- Copyright (c) 2026 Alex Gerko. Adapted from Hilbert16.Interior.ScenePartition
   at b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2 under 0BSD.
   This version allows arbitrary indices and fields with analytic representatives on tested patches. -/
module

public import Hilbert16.Interior.ScenePartition
public import Speissegger.Scalar.Model

@[expose] public section

/-! # A family of passage rules for arbitrary fields on the unit square -/

noncomputable section
open Set Filter Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Scalar
open Projection Dulac

structure System where
  Index : Type
  V : Index → Plane → Plane
  patches : ∀ {I : Type} (p : I → Index) (U : Generic I),
    Model U (fun x => V (p x.1) x.2)

/-- The scalar rules may read auxiliary finite-dimensional parameters
that depend arbitrarily on the index. -/
structure Family (S : System) (M : Set Bridge.Atom) (t : Test S.Index) where
  param : FiniteSpace
  value : S.Index → param.X
  vertical : ∀ a x, x ∈ interior (region t a) → (S.V a x).1 ≠ 0
  analytic : ∀ a, AnalyticOnNhd ℝ (S.V a) (interior (region t a))
  lifts : ∀ (P : FiniteSpace) (g : P.X →L[ℝ] param.X),
    ∃ n, ∃ T : Fin n → Terminal P.X, (∀ i, Bridge.WrittenEntry M (T i).entry) ∧ ∀ a p, g p = value a →
      ∀ x y, Surface.Runs (S.V a) (interior (region t a)) x y →
        ∃ U, interior (region t a) ⊆ U ∧ Fits T p (S.V a) U x y

def coveredOn (S : System) (M : Set Bridge.Atom) (U : Generic S.Index) :=
  ∃ t, Decision square t ∧ Supports U t ∧ Nonempty (Family S M t)

def covered (S : System) (U : Generic S.Index) := ∀ M, Bridge.Supply M → coveredOn S M U

theorem thin_family (S : System) {t : Test S.Index} {M : Set Bridge.Atom}
    (h : thin t) : Nonempty (Family S M t) := by
  refine ⟨⟨pack ℝ,fun _ => 0,fun a x hx => ?_,fun a x hx => ?_,
    fun P _ => ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun a _ _ x y hr => ?_⟩⟩⟩
  · simp [h a] at hx
  · simp [h a] at hx
  have hx := hr.start
  simp [h a] at hx

end Speissegger.Scalar
