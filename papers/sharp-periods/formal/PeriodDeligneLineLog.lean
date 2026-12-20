module

public import PeriodDeligneLine

@[expose] public section

/-! # The numerator criterion for simple logarithmic poles including infinity -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineLog
open DeligneLine DeligneKummer Polynomial
variable {B : Type} [CommRing B] {n m : ℕ} (P : Poles B n)

theorem small (i : Fin n) : P.rest i ∈ degreeLT B n := by
  nontriviality B
  apply mem_degreeLT.mpr
  apply lt_of_le_of_lt degree_le_natDegree
  have e : (P.rest i).natDegree≤n-1 := by
    unfold Poles.rest
    refine (natDegree_prod_le _ _).trans ?_
    simp [Poles.factor]
  have a := i.isLt
  exact_mod_cast (show (P.rest i).natDegree<n by omega)

def num : (Fin n → B) →ₗ[B] degreeLT B n where
  toFun x := ∑i,x i • (⟨P.rest i,small P i⟩ : degreeLT B n)
  map_add' _ _ := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,RingHom.id_apply]

theorem numerator (x) : ((num P x).val) = ∑i,x i • P.rest i := by
  change (degreeLT B n).subtype (∑i,x i • (⟨P.rest i,small P i⟩ : degreeLT B n))=_
  rw [map_sum];rfl

def invert : degreeLT B n →ₗ[B] (Fin n → B) := LinearMap.pi fun i =>
  ((P.own i).unit⁻¹:Bˣ).val • ((Polynomial.aeval (P.a i)).toLinearMap.comp (degreeLT B n).subtype)

theorem inv_num (x) : invert P (num P x)=x := by
  funext i
  change ((P.own i).unit⁻¹:Bˣ).val * Polynomial.aeval (P.a i) (num P x).val=x i
  rw [numerator,map_sum,Finset.sum_eq_single i]
  · rw [map_smul,aeval_def,Algebra.algebraMap_self,eval₂_id,smul_eq_mul,mul_left_comm,
      show ((P.own i).unit⁻¹:Bˣ).val * (P.rest i).eval (P.a i)=1 from (P.own i).unit.inv_mul,mul_one]
  · intro j _ e
    rw [map_smul,aeval_def,Algebra.algebraMap_self,eval₂_id,P.foreign e.symm,smul_zero]
  simp

theorem num_inv (x) : num P (invert P x)=x := by
  let t := degreeLTEquiv B n
  let f := (invert P).comp t.symm.toLinearMap
  let g := t.toLinearMap.comp (num P)
  have h : f*g=1 := LinearMap.ext fun v => by
    change invert P (t.symm (t (num P v)))=v
    rw [t.symm_apply_apply,inv_num]
  have a := DFunLike.congr_fun (mul_eq_one_comm.mp h) (t x)
  change t (num P (invert P (t.symm (t x)))) = t x at a
  rw [t.symm_apply_apply] at a
  exact t.injective a

theorem product (x) : P.lift P.den * P.logs x = P.lift (num P x).val := by
  change P.lift P.den * (∑i,x i • P.u i) = P.poly (num P x).val
  rw [Finset.mul_sum,numerator,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,mul_smul_comm]
  exact congrArg (x i • ·) (P.rest_eqn i).symm

/-- For a one-form f(t) dt these degree and denominator bounds
allow simple poles at the punctures and at infinity. -/
def logarithmic (x : P.Ring) : Prop :=
  ∃ q : Polynomial B,q.degree<n ∧ P.lift P.den * x = P.lift q

theorem log_iff (x : P.Ring) : logarithmic P x ↔ x∈P.logs.range := by
  constructor
  · rintro ⟨q,h,e⟩
    let t : degreeLT B n := ⟨q,mem_degreeLT.mpr h⟩
    refine ⟨invert P t,(IsLocalization.Away.algebraMap_isUnit P.den).mul_left_cancel ?_⟩
    rw [product,num_inv,e]
  rintro ⟨v,rfl⟩
  exact ⟨_,mem_degreeLT.mp (num P v).prop,product P v⟩

end SharpPeriods.DeligneLineLog


end

/-! ## Generators for the units of the punctured line over an algebraically closed field -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineLog
open DeligneLine DeligneKummer Polynomial
variable {B : Type} [Field B] [IsAlgClosed B] {n : ℕ} (P : Poles B n)

omit [IsAlgClosed B] in
theorem root {q : Polynomial B} (hu : IsUnit (P.lift q)) {x : B} (h : q.IsRoot x) : x∈range P.a := by
  by_contra! g
  have e (i) : IsUnit (x-P.a i) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun t => g ⟨i,t.symm⟩)
  exact (hu.map (P.at' x e)).ne_zero ((P.at_poly _ _ _).trans h)

variable (U : Subgroup P.Ringˣ)
    (c : ∀v:Bˣ,Units.map P.c.toMonoidHom v∈U) (a : ∀i,(P.unit i).unit∈U)

include c a in
theorem polynomial (q : Polynomial B) (v : P.Ringˣ) (hv : P.lift q = v) : v∈U := by
  have : Nontrivial P.Ring := P.injective.nontrivial
  generalize d : q.natDegree=k
  induction k using Nat.strong_induction_on generalizing q v with
  | h k ih =>
    have hq : q≠0 := by intro h; rw [h,map_zero] at hv;exact v.ne_zero hv.symm
    by_cases z : q.natDegree=0
    · let b := q.coeff 0
      have e : q=C b := eq_C_of_natDegree_eq_zero z
      have b' : IsUnit b := isUnit_iff_ne_zero.mpr (by intro h;rw [h,map_zero] at e;exact hq e)
      have h : v=Units.map P.c.toMonoidHom b'.unit := Units.ext (by rw [← hv,e,P.constant];rfl)
      rw [h];exact c _
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root q (by rw [degree_eq_natDegree hq];exact_mod_cast z)
    have e : IsUnit (P.lift q) := hv.symm ▸ v.isUnit
    obtain ⟨i,rfl⟩ := root P e hx
    obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr hx
    have g : p≠0 := by intro h;rw [h,mul_zero] at hp;exact hq hp
    have l : p.natDegree<k := by
      rw [← d,hp,natDegree_mul (monic_X_sub_C _).ne_zero g,natDegree_X_sub_C]
      omega
    rw [hp,map_mul,P.value] at e hv
    let h := isUnit_of_mul_isUnit_right e
    have u := ih _ l p h.unit rfl rfl
    rw [show v=(P.unit i).unit * h.unit from Units.ext hv.symm]
    exact U.mul_mem (a _) u

include c a in
theorem generates : U=⊤ := by
  apply top_unique
  intro v _
  obtain ⟨k,q,h⟩ := IsLocalization.Away.surj P.den (v:P.Ring)
  let u : P.Ringˣ := (IsLocalization.Away.algebraMap_isUnit P.den).unit
  have e : v * u^k∈U := polynomial P U c a q _ h.symm
  have f : u∈U := polynomial P U c a P.den u rfl
  exact (U.mul_mem_cancel_right (U.pow_mem f k)).mp e

end SharpPeriods.DeligneLineLog


end

/-! ## The intrinsic logarithmic Hodge step -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineLog
open DeligneLine DeligneKummer Polynomial
variable {B : Type} [CommRing B] {n m : ℕ} (P : Poles B n)

open DeRham
def step := ((line B P.Ring P.t).restrictScalars B).comp P.logs
abbrev logs := (step P).range

theorem log_unit (i : Fin n) : dlog B P.Ring (P.unit i).unit=line B P.Ring P.t (P.u i) := by
  change line B P.Ring (P.g i) (P.u i)=_
  rw [via,via,P.diff_g]

theorem basic (i : Fin n) : step P (Pi.single i 1)= dlog B P.Ring (P.unit i).unit := by
  change line B _ _ (P.logs _)=_
  rw [P.unit_log,log_unit]

theorem simple (v : Omega B P.Ring 1) : v∈logs P ↔ logarithmic P (contract B P.Ring P.dx v) := by
  rw [log_iff]
  constructor
  · rintro ⟨u,rfl⟩;exact ⟨u,(contract_line P _).symm⟩
  rintro ⟨u,hu⟩
  use u
  change line B P.Ring P.t (P.logs u)=v
  rw [hu,line_contract]

def subgroup : Subgroup P.Ringˣ where
  carrier := {u | dlog B P.Ring u∈logs P}
  one_mem' := by
    change dlog B P.Ring 1 ∈ logs P
    rw [dlog_one];exact Submodule.zero_mem _
  mul_mem' {a b} h g := by
    change dlog B P.Ring (a*b)∈logs P
    rw [dlog_mul];exact (logs P).add_mem h g
  inv_mem' {a} h := by
    change dlog B P.Ring a⁻¹∈logs P
    rw [dlog_inv];exact (logs P).neg_mem h

end SharpPeriods.DeligneLineLog


end

/-! ## Functoriality under every algebraic map of punctured lines -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineLog
open DeligneLine DeligneKummer Polynomial
variable {B : Type} [Field B] [IsAlgClosed B] {n : ℕ} (P : Poles B n)

open DeRham

theorem every (v : P.Ringˣ) : dlog B P.Ring v ∈ logs P := by
  have h : subgroup P=⊤ := generates P _ (fun b => by
    change dlog B P.Ring (Units.map P.c.toMonoidHom b)∈logs P
    rw [dlog_base];exact Submodule.zero_mem _) (fun i => ⟨Pi.single i 1,basic P i⟩)
  change v∈subgroup P
  rw [h];trivial

theorem intrinsic : logs P = Submodule.span B (range (dlog B P.Ring)) := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    rw [← (Pi.basisFun B (Fin n)).sum_repr v,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul,Pi.basisFun_apply,basic]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))
  apply Submodule.span_le.mpr
  rintro _ ⟨v,rfl⟩
  exact every P v

theorem natural {k} (T : Poles B k) (f : P.Ring →ₐ[B] T.Ring) (x : Omega B P.Ring 1)
    (h : x∈logs P) : pull f 1 x∈logs T := by
  obtain ⟨v,rfl⟩ := h
  rw [← (Pi.basisFun B (Fin n)).sum_repr v,map_sum,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul,Pi.basisFun_apply,basic,← IsScalarTower.algebraMap_smul P.Ring,
    pull_smul,AlgHom.commutes,IsScalarTower.algebraMap_smul,dlog_pull]
  exact Submodule.smul_mem _ _ (every T _)

structure Claims : Prop where
  logarithmic : ∀ {B : Type} [CommRing B] {n} (P : Poles B n) (x : Omega B P.Ring 1),
    x∈logs P ↔ DeligneLineLog.logarithmic P (contract B P.Ring P.dx x)
  intrinsic : ∀ {B : Type} [Field B] [IsAlgClosed B] {n} (P : Poles B n),
    logs P = Submodule.span B (range (dlog B P.Ring))
  natural : ∀ {B : Type} [Field B] [IsAlgClosed B] {n k} (P : Poles B n) (T : Poles B k)
    (f : P.Ring →ₐ[B] T.Ring) (x : Omega B P.Ring 1),x∈logs P → pull f 1 x∈logs T

theorem verified : Claims := ⟨simple,intrinsic,fun P T => natural P T⟩

end SharpPeriods.DeligneLineLog
