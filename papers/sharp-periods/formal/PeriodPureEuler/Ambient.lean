module

public import PeriodPureEuler.Basis

@[expose] public section

/-! # Homogeneous forms on the coordinate cone. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureEuler
open Koszul DeRham PureTwists
variable {ι : Type} (S : Face ι)

theorem cons {n : ℕ} (i : ι) (v : Fin n → ι) :
    wedge ℂ (X S i) n (dx S v) = dx S (Fin.cons i v) := by
  rw [dx,wedge_apply,dx]
  apply congrArg
  funext j
  cases j using Fin.cases <;> rfl

variable [LinearOrder ι] {n : ℕ}
def ambient (n : ℕ) : Submodule ℂ (A S n) :=
  ⨅t : Term ι n,(piece S (-n)).comap (((basis S n).coord t).restrictScalars ℂ)

theorem member (x : A S n) : x∈ambient S n ↔ ∀t, (basis S n).repr x t∈piece S (-n) := by
  rw [ambient,Submodule.mem_iInf]
  rfl

theorem term (v : Fin n → ι) {c : D S} (h : c∈piece S (-n)) : c • dx S v∈ambient S n := by
  rcases ordered S v with e | ⟨t,k,e⟩
  · rw [e,smul_zero]
    exact Submodule.zero_mem _
  rw [e,smul_comm c]
  apply (ambient S n).toAddSubgroup.zsmul_mem
  refine (member S _).mpr fun u => ?_
  rw [(basis S n).repr.map_smul,Module.Basis.repr_self,Finsupp.smul_apply,Finsupp.single_apply]
  split
  · simpa only [smul_eq_mul,mul_one]
  rw [smul_zero]
  exact Submodule.zero_mem _

theorem stable {c : D S} (h : c∈U S) {x : A S n} (g : x∈ambient S n) :
    c • x∈ambient S n := by
  refine (member S _).mpr fun t => ?_
  rw [(basis S n).repr.map_smul,Finsupp.smul_apply,smul_eq_mul]
  exact chart_mul S h ((member S x).mp g t)

def coordinates (n : ℕ) [Fintype ι] :
    ambient S n ≃ₗ[ℂ] (Term ι n → piece S (-n)) :=
  LinearEquiv.ofBijective
    (LinearMap.pi fun t => (((basis S n).coord t).restrictScalars ℂ).restrict
      (fun x h => (member S x).mp h t)) ⟨by
      intro x y h
      apply Subtype.ext
      exact (basis S n).repr.injective (Finsupp.ext fun t => congrArg Subtype.val (congrFun h t)),by
      intro x
      let v := (basis S n).equivFun.symm (fun i => (x i).val)
      have t (i) : (basis S n).repr v i = (x i).val :=
        congrFun ((basis S n).equivFun.apply_symm_apply _) i
      exact ⟨⟨v,(member S _).mpr (fun i => (t i).symm ▸ (x i).prop)⟩,
        funext fun i => Subtype.ext (t i)⟩⟩

theorem induction [Fintype ι] {P : A S n → Prop} (x : A S n) (h : x∈ambient S n)
    (z : P 0) (e : ∀x y,P x → P y → P (x+y))
    (a : ∀v c,c∈piece S (-n) → P (c • dx S v)) : P x := by
  rw [←(basis S n).sum_repr x]
  exact Finset.sum_induction _ _ e z (fun t _ => by rw [basis_at];exact a _ _ ((member S x).mp h t))

theorem prepend [Fintype ι] (i : ι) {c : D S} (h : c∈piece S (-1)) {x : A S n}
    (g : x∈ambient S n) : c • wedge ℂ (X S i) n x∈ambient S (n+1) := by
  refine induction S (P:=fun x => c • wedge ℂ (X S i) n x∈ambient S (n+1)) x g ?_ ?_ ?_
  · rw [map_zero,smul_zero]
    exact Submodule.zero_mem _
  · intro _ _ u v
    rw [map_add,smul_add]
    exact Submodule.add_mem _ u v
  intro v t f
  rw [(wedge _ _ _).map_smul,smul_smul,cons]
  exact term S (Fin.cons i v) (by simpa only [Nat.cast_add,Nat.cast_one,neg_add_rev] using multiply S h f)
end SharpPeriods.PureEuler
