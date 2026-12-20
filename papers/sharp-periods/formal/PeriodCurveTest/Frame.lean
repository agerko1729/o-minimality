module

public import PeriodCurveTest.Trait
public import Mathlib.RingTheory.Localization.Module

@[expose] public section

/-!
# Free square logarithmic frames of stable curve lattices
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open Set Matrix

namespace Trait

variable {k R L : Type} [Field k] [CharZero k] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field L] [Algebra k R] [Algebra k L] [Algebra R L] [IsScalarTower k R L] [IsFractionRing R L]
  (T : Trait k R L) {r : ℕ} (B : Matrix (Fin r) (Fin r) L)

def ops : Operators R (Row L r) Unit where
  op _ := T.operator B
  δ _ a := T.t * (T.regular a).choose
  leibniz _ a x := by
    rw [← IsScalarTower.algebraMap_smul L a,T.product]
    nth_rw 1 [(T.regular a).choose_spec]
    simp only [IsScalarTower.algebraMap_smul]

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem compatible : (T.euler B).Compatible (T.ops B) () := by
  have h (x : R) : T.t ∣ (T.ops B).δ () x := dvd_mul_right _ _
  refine ⟨rfl,h,fun _ => h _,fun _ a => ?_,fun _ _ => rfl⟩
  apply IsFractionRing.injective R L
  rw [map_zero]
  exact ((T.regular _).choose_spec).symm.trans (by
    change T.diff.op (algebraMap R L (algebraMap k R (Rat.castHom k a))) = 0
    rw [← IsScalarTower.algebraMap_apply k R L,T.scalar])

/-- Rows of an integral basis in the original frame. -/
structure Frame (P : Submodule R (Row L r)) where
  F : Matrix (Fin r) (Fin r) L
  unit : IsUnit F
  A : Matrix (Fin r) (Fin r) R
  span : Submodule.span R (range fun i => F i) = P
  rule : ∀ j, (T.euler B).op (F j) = mix A (fun i => F i) j

theorem frame (P : Submodule R (Row L r)) (hp : P.FG) (hu : Nearby.Full T.t P)
    (hs : (T.euler B).Stable P) : Nonempty (T.Frame B P) := by
  let : Module.Finite R P := Module.Finite.of_fg hp
  suffices ∀ d, Module.Basis (Fin d) R P → Nonempty (T.Frame B P) from this _ (Module.finBasis R P)
  intro d b
  let F : Matrix (Fin d) (Fin r) L := P.subtype ∘ b
  have hi : LinearIndependent R (fun i => F i) := b.linearIndependent.map' P.subtype P.ker_subtype
  have he : Submodule.span R (range fun i => F i) = P := by
    rw [show (range fun i => F i) = P.subtype '' range b from range_comp ..,← Submodule.map_span,b.span_eq,
      Submodule.map_top,P.range_subtype]
  have hw : Submodule.span L (range fun i => F i) = ⊤ := span_field (R := R) (by
    rw [he];exact Nearby.span_of_full P T.prime.ne_zero hu)
  have hl : LinearIndependent L (fun i => F i) := (LinearIndependent.iff_fractionRing R L).mp hi
  have hr : d = r := by
    have hd := Module.finrank_eq_card_basis (Module.Basis.mk hl hw.ge)
    simpa using hd.symm
  subst d
  have hm (j) : ∃ a : Fin r → R, ∑ i, a i • F i = (T.euler B).op (F j) := by
    apply (Submodule.mem_span_range_iff_exists_fun R).mp
    rw [he]
    exact hs (b j).property
  choose A hA using hm
  obtain ⟨G,hG⟩ := recover_of_span F hw
  exact ⟨⟨F,isUnit_of_mul_isUnit_right (hG.symm ▸ isUnit_one),A,he,fun i => (hA i).symm⟩⟩

namespace Frame

variable {T B} {P : Submodule R (Row L r)} (H : T.Frame B P)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R L] in
theorem equation (i j : Fin r) :
    T.diff.op (H.F i j) + (H.F * B) i j = (H.A.map (algebraMap R L) * H.F) i j := by
  have h := congrFun (H.rule i) j
  simp only [mix,Finset.sum_apply,Algebra.smul_def] at h
  exact h

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem tame {q : List ℚ} (h : ∀ a b, T.t ∣ packet (T.euler B).constants H.A q a b) :
    (T.euler B).Tame P q := by
  rw [← H.span]
  exact (T.compatible B).tame_frame H.rule h

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem divisible {q : List ℚ} (h : (T.euler B).Tame P q) (j k : Fin r) :
    T.t ∣ packet (T.euler B).constants H.A q j k := by
  let G := packet (T.euler B).constants H.A q
  have hi : LinearIndependent R (fun i => H.F i) :=
    (LinearIndependent.iff_fractionRing R L).mpr (Matrix.linearIndependent_rows_of_isUnit H.unit)
  have hk := (T.compatible B).frame_packet H.rule q j
  rw [H.span] at hk
  have hm := (lower P T.t).sub_mem (h.factors (H.span ▸ Submodule.subset_span (mem_range_self j))) hk
  rw [sub_sub_cancel] at hm
  obtain ⟨x,hx,he⟩ := hm
  have hy : x ∈ Submodule.span R (range fun i => H.F i) := H.span.symm ▸ hx
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hy
  have hz : ∑ i, (G j i - T.t*v i) • H.F i = 0 := by
    simp only [sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum,hv]
    exact sub_eq_zero.mpr he.symm
  exact ⟨v k,sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hi _ hz k)⟩

end Frame
end Trait

end SharpPeriods.CurveTest
