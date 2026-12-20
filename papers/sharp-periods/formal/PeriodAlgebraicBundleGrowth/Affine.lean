module

public import PeriodAlgebraicBundleGrowth.FirstOrder
public import PeriodSpecializationDimension.Elimination
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.QuasiFinite.Basic
public import PeriodAlgebraicBundle.FunctionField
public import Mathlib.RingTheory.Unramified.LocalStructure

@[expose] public section

/-! # Finite normalization with the prescribed number of parameters -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrowth.Dimension

open Order
variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

theorem polynomial (K : Type) [Field K] (n : ℕ) : ringKrullDim (MvPolynomial (Fin n) K) = n := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,Nat.card_fin]
  have h : ringKrullDim K = 0 := le_antisymm (Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 0 K)) ringKrullDim_nonneg_of_nontrivial
  rw [h,zero_add]

theorem quasi [Algebra R S] [Algebra.QuasiFinite R S] : ringKrullDim S ≤ ringKrullDim R := by
  let f := PrimeSpectrum.comap (algebraMap R S)
  have hf : Monotone f := fun _ _ h => Ideal.comap_mono h
  have h (p : PrimeSpectrum R) : Order.krullDim (f ⁻¹' {p}) ≤ 0 := by
    rw [Order.krullDim_eq_of_orderIso (PrimeSpectrum.preimageOrderIsoFiber R S p),← ringKrullDim]
    exact Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 0 (p.asIdeal.Fiber S))
  simpa only [ringKrullDim,Nat.cast_zero,zero_add,one_mul,add_zero] using
    (Order.krullDim_le_of_krullDim_preimage_le' (m := 0) f hf h)

variable [Algebra K R] [Algebra.FiniteType K R] [Nontrivial R] {n : ℕ}

theorem normalized (h : ringKrullDim R ≤ n) :
    ∃ l ≤ n, ∃ g : MvPolynomial (Fin l) K →ₐ[K] R, g.toRingHom.Finite := by
  obtain ⟨l,g,hi,hf⟩ := exists_finite_inj_algHom_of_fg K R
  let A := MvPolynomial (Fin l) K
  let _ := g.toRingHom.toAlgebra
  have _ : Module.Finite A R := hf
  have he : (l : WithBot ℕ∞) ≤ ringKrullDim R := SpecializationDimension.dim_ascend A R hi (polynomial K l).ge
  exact ⟨l,by exact_mod_cast he.trans h,g,hf⟩

variable {M : Type} [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M] [Module.Finite R M]

theorem holonomic (P : Weyl K n M) (hT : ∀ i, Polynomials.FirstOrder R (P.action i))
    (h : ringKrullDim R ≤ n) : P.Holonomic := by
  obtain ⟨l,hl,g,hg⟩ := normalized (K := K) h
  exact Polynomials.of_finite P g hg hl hT

end SharpPeriods.AlgebraicBundleGrowth.Dimension


end

/-! ## Holonomicity of a smooth affine connection -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrowth.Affine

open Tower Polynomials
variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M] [Module ℂ M]
    [IsScalarTower ℂ R M] (F : FormalConnection.Flat R M)
    {n : ℕ} {u : Fin n → R} {d : Fin n → Derivation ℂ R R} (c : Variation.Coordinates u d)

def operator (v : Derivation ℂ R R) : Module.End ℂ M where
  toFun := F.apply v
  map_add' := map_add _
  map_smul' a b := by
    change F.apply v (a • b) = a • F.apply v b
    rw [← IsScalarTower.algebraMap_smul R,F.leibniz,Derivation.map_algebraMap,zero_smul,zero_add,
      IsScalarTower.algebraMap_smul]

theorem commute (a b : R) : Commute (mult (M := M) ℂ a) (mult ℂ b) :=
  LinearMap.ext fun x => smul_comm a b x

theorem derivative (v : Derivation ℂ R R) (a : R) : bracket (operator F v) (mult ℂ a) = mult ℂ (v a) :=
  LinearMap.ext fun x => by
    change F.apply v (a • x) - a • F.apply v x = v a • x
    rw [F.leibniz,add_sub_cancel_right]

def action : Weyl ℂ n M where
  x i := mult ℂ (u i)
  d i := operator F (d i)
  xx _ _ := commute _ _
  dd i j := LinearMap.ext fun w => by
    have e := F.bracket (d i) (d j) 0 (fun x => (sub_eq_zero.mpr (c.commute i j x)).symm) w
    rw [map_zero] at e
    exact sub_eq_zero.mp e.symm
  dx i j := by
    rw [derivative,c.dual]
    by_cases h : i=j
    · simp only [ite_eq_left h]
      exact LinearMap.ext (one_smul R)
    simp only [ite_eq_right h]
    exact LinearMap.ext (zero_smul R)

theorem ordinary (i) : FirstOrder R ((action F c).action i) := by
  intro a b
  cases i with
  | inl i =>
    change Commute (bracket (mult ℂ (u i)) (mult ℂ a)) (mult ℂ b)
    rw [bracket_zero (commute _ _)]
    exact Commute.zero_left _
  | inr i =>
    change Commute (bracket (operator F (d i)) (mult ℂ a)) (mult ℂ b)
    rw [derivative]
    exact commute _ _

include c in
theorem dimension [Algebra.Smooth ℂ R] : ringKrullDim R ≤ n := by
  let A := MvPolynomial (Fin n) ℂ
  let f : A →ₐ[ℂ] R := MvPolynomial.aeval u
  let _ : Algebra A R := f.toRingHom.toAlgebra
  have _ : Algebra.Etale A R := RingHom.etale_algebraMap.mp (SpecializationModules.etale c)
  exact (Dimension.quasi (R := A) (S := R)).trans_eq (Dimension.polynomial ℂ n)

/-- No degree or height bounds on the flat connection are required. -/
theorem holonomic [Algebra.Smooth ℂ R] [Nontrivial R] [Module.Finite R M] : (action F c).Holonomic :=
  Dimension.holonomic (action F c) (ordinary F c) (dimension c)

def structureSheaf (R : Type) [CommRing R] [Algebra ℂ R] : FormalConnection.Flat R R where
  apply := {
    toFun δ := δ.toLinearMap.toAddMonoidHom
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  leibniz δ a b := by
    change δ (a*b) = δ a * b + a * δ b
    rw [δ.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm b]
  bracket _ _ _ h := h

theorem functions [Algebra.Smooth ℂ R] [Nontrivial R] : (action (structureSheaf R) c).Holonomic :=
  holonomic (structureSheaf R) c

end SharpPeriods.AlgebraicBundleGrowth.Affine
