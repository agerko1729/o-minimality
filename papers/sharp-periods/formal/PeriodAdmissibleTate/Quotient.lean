module

public import PeriodAdmissibleTate.Isometry

@[expose] public section

/-!
# From finite order on a graded quotient to a weight drop
-/

noncomputable section

namespace SharpPeriods.AdmissibleTate

open Set Function RelativeBetti
open Hodge.Decomposition
open scoped ComplexOrder
set_option autoImplicit false


variable {V : Type} [AddCommGroup V] [Module ℂ V] (A : V ≃ₗ[ℂ] V) {X Y : Submodule ℂ V}
  (a : RationalHodge.Agrees A X X) (b : RationalHodge.Agrees A Y Y) {m : ℕ}

theorem quotient (h : (RationalHodge.map A a b).toLinearMap^m=1) :
    MapsTo (A.toLinearMap^m-1 : Module.End ℂ V) Y X := by
  let g := (RationalHodge.restrict A b).toLinearMap
  let q := (RationalHodge.low X Y).mkQ
  have e (v : Y) : ((g^m) v).val=(A.toLinearMap^m) v.val :=
    Monodromy.intertwine Y.subtype.toAddMonoidHom g _ m (RationalHodge.restriction A b) v
  have u (v : Y) : q ((g^m) v)=q v := by
    have t := Monodromy.intertwine q.toAddMonoidHom g (RationalHodge.map A a b).toLinearMap m
      (fun x => (RationalHodge.map_eq A a b x).symm) v
    rw [h] at t
    exact t
  intro v hv
  let y : Y := ⟨v,hv⟩
  have t : q ((g^m) y - y)=0 := by rw [map_sub,u,sub_self]
  have p := (Submodule.Quotient.mk_eq_zero _).mp t
  change ((g^m) y).val-v ∈ X at p
  rw [e] at p
  exact p


end SharpPeriods.AdmissibleTate
