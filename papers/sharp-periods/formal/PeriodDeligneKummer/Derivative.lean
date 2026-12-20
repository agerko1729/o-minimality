module

public import PeriodDeligneKummer.Fractions
public import PeriodLocalization.Etale

@[expose] public section

/-! # The derivation in the coordinate of the punctured line -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneKummer
open Polynomial
variable {B A : Type} [CommRing B] [CommRing A] {n m : ℕ}

namespace Poles
variable (P : Poles B n)

theorem baseChange : IsBaseChange P.Ring (KaehlerDifferential.map B B (Polynomial B) P.Ring) := KaehlerDifferential.isBaseChange_of_formallyEtale B (Polynomial B) P.Ring
def form : KaehlerDifferential B P.Ring →ₗ[P.Ring] P.Ring :=
  P.baseChange.lift ((Algebra.linearMap _ P.Ring).comp (Polynomial.derivative' (R:=B)).liftKaehlerDifferential)
def dx := P.form.compDer (KaehlerDifferential.D B P.Ring)

theorem dx_poly (q : Polynomial B) : P.dx (P.lift q)=P.lift q.derivative := by
  change P.form (KaehlerDifferential.D B P.Ring (P.lift q)) = _
  rw [← KaehlerDifferential.map_D B B (Polynomial B) P.Ring,form,IsBaseChange.lift_eq,
    LinearMap.comp_apply,Derivation.liftKaehlerDifferential_comp_D]
  rfl

theorem dx_t : P.dx P.t=1 := by rw [t,dx_poly,derivative_X,map_one]

variable {M : Type} [AddCommGroup M] [Module B M] [Module P.Ring M]
  (D : Derivation B P.Ring M)
theorem diff_g (i) : D (P.g i)=D P.t := by rw [g,map_sub,D.map_algebraMap,sub_zero]
theorem diff_u (i) : D (P.u i)=-(P.u i)^2 • D P.t := by rw [D.leibniz_of_mul_eq_one (P.mul' i),P.diff_g]

theorem dx_part (i) (k:ℕ) : P.dx (P.part i k)= -((k+1:B) • P.part i (k+1)) := by
  unfold part
  rw [Derivation.leibniz_pow,Nat.add_sub_cancel,P.diff_u,P.dx_t,smul_eq_mul,smul_eq_mul,
    mul_one,mul_neg,← pow_add,← Nat.cast_smul_eq_nsmul B,Nat.cast_add,Nat.cast_one,smul_neg]

theorem vanishing (h : D P.t=0) (z) : D z=0 := by
  have ha : P.all ≤ D.toLinearMap.ker := by
    refine sup_le ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨q,rfl⟩
      change D (P.lift q)=0
      induction q using Polynomial.induction_on' with
      | add f g hf hg => rw [map_add,map_add,hf,hg,zero_add]
      | monomial k c =>
        rw [← C_mul_X_pow_eq_monomial,map_mul,P.constant,map_pow,Derivation.leibniz,D.map_algebraMap,
          Derivation.leibniz_pow,show D (P.lift X)=0 from h,smul_zero,smul_zero,smul_zero,smul_zero,zero_add]
    rintro _ ⟨⟨i,k⟩,rfl⟩
    change D (P.part i k)=0
    rw [part,D.leibniz_pow,P.diff_u,h,smul_zero,smul_zero,smul_zero]
  rw [P.spans] at ha
  exact ha (Submodule.mem_top (x:=z))

theorem derivation [IsScalarTower B P.Ring M] (x) : D x=P.dx x • D P.t := by
  let v := (LinearMap.toSpanSingleton P.Ring M (D P.t)).compDer P.dx
  have h : (D-v) P.t=0 := by
    change D P.t-P.dx P.t • D P.t=0
    rw [P.dx_t,one_smul,sub_self]
  exact sub_eq_zero.mp (P.vanishing _ h x)

end Poles

end SharpPeriods.DeligneKummer


end

/-! ## Coefficients and residues in the relative coordinate -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneKummer
open Polynomial
variable {B A : Type} [CommRing B] [CommRing A] {n m : ℕ}

namespace Poles
variable (P : Poles B n)

theorem generate (M : Submodule B P.Ring) (h : ∀q,P.lift q∈M) (e : ∀i k,P.part i k∈M) : M=⊤ := by
  refine top_unique (P.spans.ge.trans (sup_le ?_ (Submodule.span_le.mpr ?_)))
  · rintro _ ⟨q,rfl⟩;exact h q
  rintro _ ⟨⟨i,k⟩,rfl⟩;exact e i k

theorem ext {V : Type} [AddCommGroup V] [Module B V] (f g : P.Ring →ₗ[B] V)
    (t : ∀q,f (P.lift q)=g (P.lift q)) (e : ∀i k,f (P.part i k)=g (P.part i k)) :
    f=g := by
  have h := P.generate (f-g).ker (fun q => sub_eq_zero.mpr (t q))
    (fun i k => sub_eq_zero.mpr (e i k))
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp h)

theorem polar_single (i k) : P.polar (Finsupp.single (i,k) 1) = P.part i k := by
  simp [polar]

theorem basis_poly (q) : P.basis.symm (P.lift q)=(q,0) := by
  apply P.basis.injective
  rw [LinearEquiv.apply_symm_apply]
  change P.lift q=P.lift q + P.polar 0
  rw [map_zero,add_zero]

theorem basis_part (i k) : P.basis.symm (P.part i k)=(0,Finsupp.single (i,k) 1) := by
  apply P.basis.injective
  rw [LinearEquiv.apply_symm_apply]
  change P.part i k=P.lift 0+P.polar (Finsupp.single (i,k) 1)
  rw [map_zero,zero_add,P.polar_single]

def coeff (i : Fin n) (k : ℕ) : P.Ring →ₗ[B] B :=
  ((Finsupp.lapply (i,k)).comp (LinearMap.snd B _ _)).comp P.basis.symm.toLinearMap

theorem coeff_poly (i k q) : P.coeff i k (P.lift q)=0 := by
  change (P.basis.symm (P.lift q)).2 (i,k)=_
  rw [P.basis_poly];rfl
theorem coeff_part (i k j l) : P.coeff i k (P.part j l)=if j=i ∧ l=k then 1 else 0 := by
  change (P.basis.symm (P.part j l)).2 (i,k)=_
  rw [P.basis_part]
  simp only [Finsupp.single_apply,Prod.mk.injEq]

abbrev residue (i : Fin n) := P.coeff i 0
theorem no_residue (i x) : P.residue i (P.dx x) = 0 := by
  have he : (P.residue i).comp P.dx.toLinearMap = 0 := by
    apply P.ext
    · intro q
      change P.coeff i 0 (P.dx (P.lift q))=0
      rw [P.dx_poly,P.coeff_poly]
    intro j k
    change P.coeff i 0 (P.dx (P.part j k))=0
    rw [P.dx_part,map_neg,map_smul,P.coeff_part,ite_eq_right (by omega),smul_zero,neg_zero]
  exact DFunLike.congr_fun he x

theorem next (i k x) : P.coeff i (k+1) (P.dx x) = -((k+1:B) * P.coeff i k x) := by
  have he : (P.coeff i (k+1)).comp P.dx.toLinearMap = -((k+1:B) • P.coeff i k) := by
    apply P.ext
    · intro q
      change P.coeff i (k+1) (P.dx (P.lift q))= -((k+1:B)*P.coeff i k (P.lift q))
      rw [P.dx_poly,P.coeff_poly,P.coeff_poly,mul_zero,neg_zero]
    intro j l
    change P.coeff i (k+1) (P.dx (P.part j l))= -((k+1:B)*P.coeff i k (P.part j l))
    rw [P.dx_part,map_neg,map_smul,P.coeff_part,P.coeff_part]
    by_cases hl : l=k
    · subst l;simp
    simp [hl]
  exact DFunLike.congr_fun he x

def res : P.Ring →ₗ[B] (Fin n → B) := LinearMap.pi P.residue
def logs : (Fin n → B) →ₗ[B] P.Ring where
  toFun x := ∑i,x i • P.u i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' x y := by simp [Finset.smul_sum,smul_smul]

theorem identity (v) : P.res (P.logs v)=v := by
  funext i
  change P.coeff i 0 (∑j,v j • P.u j)=v i
  have t (j) : P.coeff i 0 (P.u j)=if j=i then 1 else 0 := by
    simpa [part] using P.coeff_part i 0 j 0
  simp [map_sum,map_smul,t]

theorem vanishes_on (x) : P.res (P.dx x)=0 := funext fun i => P.no_residue i x

end Poles

end SharpPeriods.DeligneKummer
