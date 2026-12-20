module

public import PeriodPureProj.Proper

@[expose] public section

/-! # The standard graded coordinate ring of a homogeneous cone -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureCone
open Koszul SmoothProj Schemes

open Polynomial
variable {ι B : Type} [CommRing B] [Algebra ℂ B] (q : ι → B)

/-- Adjoin the affine coordinates with a single homogeneous variable. -/
def build : MvPolynomial ι ℂ →ₐ[ℂ] Polynomial B :=
  MvPolynomial.aeval (fun i => monomial 1 (q i))

abbrev Ring := ↥(build q).range
abbrev point (i : ι) : Ring q := (build q).rangeRestrict (MvPolynomial.X i)
def ev : Ring q →ₐ[ℂ] B :=
  ((aeval (1 : B)).restrictScalars ℂ).comp (build q).range.val

theorem point_val (i) : (point q i).val = monomial 1 (q i) := MvPolynomial.aeval_X _ i

theorem evaluate (i) : ev q (point q i) = q i := by
  change aeval (1 : B) (point q i).val = q i
  rw [point_val,aeval_monomial,one_pow,mul_one];rfl

theorem onto : Surjective (MvPolynomial.aeval (point q) : MvPolynomial ι ℂ →ₐ[ℂ] Ring q) := by
  have h : MvPolynomial.aeval (point q) = (build q).rangeRestrict := by
    apply MvPolynomial.algHom_ext
    intro i;rw [MvPolynomial.aeval_X]
  rw [h]
  rintro ⟨x,v,rfl⟩
  exact ⟨v,rfl⟩

instance finite [Finite ι] : Algebra.FiniteType ℂ (Ring q) :=
  Algebra.FiniteType.of_surjective _ (onto q)

/-- Dehomogenizing at the external variable 1 recovers a homogeneous
element uniquely when its degree is known. -/
def grading (n : ℕ) : Submodule ℂ (Ring q) where
  carrier := {x | x.val = monomial n (ev q x)}
  zero_mem' := by change (0 : Polynomial B) = _;rw [map_zero,map_zero]
  add_mem' a b := by
    rename_i x y;change x.val+y.val = _
    rw [map_add,map_add,←a,←b]
  smul_mem' c x a := by
    change c • x.val = _
    rw [map_smul,←smul_monomial,←a]

theorem ext {n : ℕ} {a b : Ring q} (u : a ∈ grading q n) (v : b ∈ grading q n)
    (e : ev q a = ev q b) : a = b := by
  exact Subtype.ext (u.trans ((congrArg (monomial n) e).trans v.symm))

theorem homogeneous (i) : point q i ∈ grading q 1 := by
  change (point q i).val = monomial _ _
  rw [evaluate,point_val]

instance monoid : SetLike.GradedMonoid (grading q) where
  one_mem := by change (1 : Polynomial B) = _;rw [map_one,monomial_zero_left,map_one]
  mul_mem := by
    intro i j x y a b
    change x.val * y.val = monomial _ _
    rw [a,b,map_mul,monomial_mul_monomial]

theorem decomposition : DirectSum.IsInternal (grading q) := by
  apply (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
  constructor
  · intro i
    let L := ((lcoeff B i).restrictScalars ℂ).comp (build q).range.val.toLinearMap
    have e : (⨆ j,⨆ (_ : j ≠ i), grading q j) ≤ L.ker := by
      refine iSup₂_le fun j h x a => ?_
      change x.val.coeff i = 0
      rw [a,coeff_monomial,ite_eq_right h]
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    have z : x.val.coeff i = 0 := e hy
    rw [hx,coeff_monomial,ite_eq_left rfl] at z
    exact ext q hx (Submodule.zero_mem _) (z.trans (map_zero _).symm)
  let V := ⨆ n,grading q n
  have has {n : ℕ} {z : Ring q} (hz : z ∈ grading q n) : z ∈ V := (le_iSup (grading q) n) hz
  apply top_unique
  intro x hx;clear hx
  obtain ⟨u,rfl⟩ := onto q x
  change MvPolynomial.aeval (point q) u ∈ V
  induction u using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C,Algebra.algebraMap_eq_smul_one]
    exact V.smul_mem _ (has (SetLike.one_mem_graded _))
  | add u v hu hv => rw [map_add];exact V.add_mem hu hv
  | mul_X u i hu =>
    rw [map_mul,MvPolynomial.aeval_X]
    have h : V ≤ V.comap (LinearMap.mulRight ℂ (point q i)) :=
      iSup_le fun n _ a => has (SetLike.mul_mem_graded a (homogeneous q i))
    exact h hu

instance graded : GradedRing (grading q) :=
  { monoid q,(decomposition q).chooseDecomposition _ with }

theorem standard : Proj.Standard ℂ (point q) (grading q) :=
  Proj.standard ℂ (point q) (grading q) (homogeneous q) (onto q)

end SharpPeriods.PureCone
