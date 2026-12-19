module

public import PeriodSchemes.Chart
public import PeriodSchemes.Coordinates
public import PeriodSchemes.Denominator

@[expose] public section

/-!
# Clearing denominators in the affine chart changes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open MvPolynomial

namespace Chart

variable {X : Space} (C D : Chart X)
  (E : AffineRings.Affine C.ring) (F : AffineRings.Affine D.ring)
  (d : C.ring) (h : Inside C.enter D.enter d)

def localArrow : D.ring →ₐ[ℂ] Away d :=
  algebraMapOf (restrict C.enter D.enter d h)

def carry (x : window d) : Character D.ring := (extend d x).comp (C.localArrow D d h)

theorem carried (x : window d) : D.map (C.carry D d h x) = C.map x.val := by
  change along D.enter (specMap ((extend d x).comp (algebraMapOf (restrict C.enter D.enter d h)))) = _
  rw [← affine_apply,restrict_at]
  rfl

/-- A regular coordinate change on the entire principal open.
No denominator zero is introduced on that neighborhood. -/
theorem local_piece : ∃ P : Cech.ComplexFraction E.number F.number,
    (∀ x, eval (coords E x) P.den ≠ 0 ↔ x ∈ window d) ∧
    (∀ x : window d, P.value (coords E x.val) = coords F (C.carry D d h x)) := by
  let g := C.localArrow D d h
  obtain ⟨k,hk,r,hr⟩ := common_denominator d (g ∘ F.gen)
  refine ⟨⟨fun i => E.lift (r i), E.lift (d^k)⟩,?_,?_⟩
  · intro x
    rw [eval_coords]
    exact positive_window d hk x
  intro x
  funext i
  change eval (coords E x.val) (E.lift (r i)) / eval (coords E x.val) (E.lift (d^k)) = _
  rw [eval_coords,eval_coords]
  exact (hr x i).symm

def piece := (C.local_piece D E F d h).choose

theorem valid (x : Character C.ring) :
    eval (coords E x) (C.piece D E F d h).den ≠ 0 ↔ x ∈ window d :=
  (C.local_piece D E F d h).choose_spec.1 x

theorem lands (x : Character C.ring) (hx : eval (coords E x) (C.piece D E F d h).den ≠ 0) :
    ∃ y, D.map y = C.map x ∧ (C.piece D E F d h).value (coords E x) = coords F y := by
  let z : window d := ⟨x,(C.valid D E F d h x).mp hx⟩
  exact ⟨C.carry D d h z,C.carried D d h z,(C.local_piece D E F d h).choose_spec.2 z⟩

end Chart
end SharpPeriods.Schemes
