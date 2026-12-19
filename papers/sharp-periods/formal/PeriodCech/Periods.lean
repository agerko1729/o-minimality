module

public import PeriodCech.Density
public import PeriodCech.Induced
public import PeriodCech.Invariance

@[expose] public section

/-!
# Agreement of ordinary periods under refinement and coboundaries
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN MeasureTheory Filter

namespace Refinement

variable {X : Type} [TopologicalSpace X] {a b m l k n N : ℕ}
  {U : Cover X m} {V : Cover X l} {A : Set X}
  {D : Diagram.Bundle (shape m) (RealSpace a)} {E : Diagram.Bundle (shape l) (RealSpace b)}
  {t : RealSpace a} {s : RealSpace b}
  (F : Refinement U V) (P : U.Atlas A (D.fiber t)) (Q : V.Atlas A (E.fiber s))
  (C : Diagram.Coordinates D) (M : Diagram.Coordinates E)

namespace Compatible

variable {F P Q C M} {ω θ : Diagram.Forms C} {η : Diagram.Forms M}
  {W : Set (RealSpace a)} (h : F.Compatible P Q k ω η θ) (hC : C.Maps W N) (ht : t ∈ W)

include h hC ht in
theorem evaluates_cycle (x : (D.fiber t).cycles k) (hx : C.Tame t x.val) :
    (ω.cochain t).total k x.val = (η.cochain s).total k (F.cycle P Q x).val := by
  let Z := F.pullback P Q (η.cochain s)
  have he (d i) : ω.cochain t d i (x.val d i) - Z d i (x.val d i) =
      (θ.cochain t).check d i (x.val d i) := by
    by_cases hd : d+(shape m).level i = k
    · exact supported_ext (fun _ hu => evaluate_atom h hC ht hd hu) (hx d i)
    rw [x.2.1 d i hd,map_zero,map_zero,map_zero,sub_self]
  change _ = (η.cochain s).total k (F.forward P Q x.val)
  rw [read_period]
  apply sub_eq_zero.mp
  change (∑ d ∈ Finset.range (k+1), ∑ i, ω.cochain t d i (x.val d i)) -
    (∑ d ∈ Finset.range (k+1), ∑ i, Z d i (x.val d i)) = 0
  simp only [← Finset.sum_sub_distrib,he]
  exact differential_cycle (θ.cochain t) x

include h hC ht in
theorem transfers (v : (E.fiber s).H k → ℂ) (hv : η.Evaluates s k v) :
    ω.Evaluates t k (v ∘ classes P Q k) := by
  intro x hx
  rw [Function.comp_apply,F.classes_project]
  have hm : M.Tame s (F.cycle P Q x).val := h.maps.forward hx
  exact (hv (F.cycle P Q x) hm).trans (evaluates_cycle h hC ht x hx).symm

theorem same_periods (R : Diagram.Geometry D k N) (hp : t ∈ R.valid)
    {u v : H A k → ℂ} {α γ : Diagram.Forms R.coords}
    (hh : F.Compatible P Q k α η γ) (hu : α.Evaluates t k (u ∘ P.equiv k))
    (hv : η.Evaluates s k (v ∘ Q.equiv k)) : u = v := by
  funext y
  obtain ⟨x,hx,he⟩ := (R.maps.support hp).lift_class (R.cancel t hp)
    (R.shift t hp).some ((P.equiv k).symm y)
  have hs := (R.maps.all_iff hp _).mp hx
  have hz := (hu x hs).trans ((transfers hh R.maps hp _ hv x hs).symm)
  simpa only [classes,Function.comp_apply,Equiv.trans_apply,he,Equiv.apply_symm_apply] using hz

end Compatible

end Refinement
end SharpPeriods.Cech
