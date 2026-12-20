module

public import PeriodAlgebraicBundleNode
public import PeriodSpecializationFree.Theorem
public import PeriodAlgebraicBundleGrowth.Generic

@[expose] public section

/-! # A generic free basis for holonomic affine Weyl modules -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

open AlgebraicBundleGrowth SpecializationFree
namespace Basis

variable {K A M : Type} [Field K] [CharZero K] [CommRing A] [IsDomain A] [Algebra K A]
    [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M] {n : ℕ}
    (P : Weyl K n M) (t : Fin n → A)
    (hx : ∀ i, P.x i = Polynomials.mult K (t i))

include hx in
omit [CharZero K] [IsDomain A] in
theorem derivative (i : Fin n) (p : MvPolynomial (Fin n) K) (w : M) :
    P.d i (MvPolynomial.aeval t p • w) = MvPolynomial.aeval t (MvPolynomial.pderiv i p) • w +
      MvPolynomial.aeval t p • P.d i w := by
  have h (j : Fin n) (v : M) : P.d i (t j • v) =
      MvPolynomial.aeval t (MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial _ K)) • v + t j • P.d i v := by
    have e := P.dx_apply i j v
    rw [hx] at e
    change P.d i (t j • v) - t j • P.d i v = _ at e
    rw [sub_eq_iff_eq_add.mp e]
    by_cases h : i=j <;> simp [h]
  induction p using MvPolynomial.induction_on generalizing w with
  | C a => simp
  | add p q h g => simp only [map_add,add_smul,h,g]; abel
  | mul_X p j ih =>
    rw [MvPolynomial.pderiv_mul]
    simp only [map_add,map_mul,MvPolynomial.aeval_X,add_smul,mul_smul,ih,h,smul_add,add_assoc]

include hx in
omit [IsDomain A] in
theorem generated (h : P.Holonomic) : Generated A (fun i => (P.d i).toAddMonoidHom) := by
  obtain ⟨S,⟨v,hv⟩,hs⟩ := h.finite
  let e := (Fintype.equivFin v).symm
  refine ⟨_,fun i => (e i).val,fun T he hd => ?_⟩
  let L := T.restrictScalars K
  have hw : P.Stable L := by
    rintro (i|i) w h
    · change P.x i w ∈ T
      rw [hx]; exact T.smul_mem _ h
    exact hd i h
  have ht : S ≤ L := by
    rw [← hv,Submodule.span_le]
    intro w h'
    change w ∈ T
    simpa using he (e.symm ⟨w,h'⟩)
  exact top_unique fun _ _ => (hs ▸ P.hull_le hw ht) (Submodule.mem_top)

include hx in
theorem free (ht : Bijective (MvPolynomial.aeval (R := K) t)) (hp : P.Holonomic) :
    ∃ a : A, a ≠ 0 ∧ BasisOn a M := by
  have hd : Leibniz A (fun i => (P.d i).toAddMonoidHom) := by
    intro i a w
    obtain ⟨p,rfl⟩ := ht.2 a
    exact ⟨_,derivative P t hx i p w⟩
  refine generic_basis hd (generated P t hx hp) ?_
  obtain ⟨V,C,hv,ha,hc⟩ := hp
  have h (i) : V.Steps 1 (Polynomials.mult K (t i)) := by rw [← hx]; exact ha (.inl i)
  exact ⟨_,fun _ _ e => Generic.rank_bound t ht.1 h e hv hc⟩

end Basis

end SharpPeriods.AlgebraicBundleLine
