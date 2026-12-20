module

public import PeriodRelativeBettiBaseChange.Locus
public import PeriodRelativeBettiBaseChange.Tame

@[expose] public section

/-!
# Simultaneous marked deformations of a whole algebraic fiber
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open SharpLN.LN Set Topology Stokes.Description Hyperdescent CategoryTheory AlgebraicGeometry
open scoped Classical Schemes
open Schemes RealCharts

namespace Marked

variable {X Y S : Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left] [T2Space (Point X)]

theorem deforms {Z W : Set (Point X)} (hz : ∀ C, (chart C).Valid (· ∈ Z))
    (hw : ∀ C, (chart C).Valid (· ∈ W)) (hc : IsClosed W) : Deforms Z W := by
  obtain ⟨_,A,e,ha,he⟩ := Padding.global (X := X)
  have eq (P : Set (Point X)) : Subtype.val ⁻¹' ((Subtype.val ∘ e) '' P) = e.symm ⁻¹' P := by
    ext x
    constructor
    · rintro ⟨y,hy,hh⟩
      change e.symm x ∈ P
      rw [← show e y = x from Subtype.ext hh,e.symm_apply_apply]
      exact hy
    intro h
    exact ⟨_,h,congrArg Subtype.val (e.apply_symm_apply x)⟩
  have h : IsClosed ((Subtype.val : A → _) ⁻¹' ((Subtype.val ∘ e) '' W)) := by
    rw [eq]
    exact hc.preimage e.symm.continuous
  have d := deforms_real ha (he Z hz) (he W hw) h
  rw [eq,eq] at d
  exact d.homeo e.symm (fun _ => Iff.rfl) (fun _ => Iff.rfl)

theorem scheme (p : X ⟶ S) (i : Y ⟶ X) [IsClosedImmersion i.left] (s : Point S) :
    Deforms {x | along p x = s} (range (along i)) := by
  let _ := IntegralChains.of_closed i
  let _ := IntegralChains.compact i
  exact deforms (fun C => Padding.fiber_valid C p s) (fun C => Padding.image_valid C i)
    (closed_embedding i).isClosed_range

end Marked

end SharpPeriods.RelativeBetti.BaseChange
