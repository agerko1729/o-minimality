module

public import PeriodAlgebraicBundleGM.Frame
public import PeriodSmoothDescent.Forms

@[expose] public section

/-! # The Kähler complex over a general complex base ring -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRelative

open AlgebraicBundleLine AlgebraicBundleGM DeRham
variable (B R : Type) [CommRing B] [Algebra ℂ B] [CommRing R] [Algebra ℂ R]
    [Algebra B R] [IsScalarTower ℂ B R] {n : ℕ} (D : Coframe.Coordinates ℂ B (Fin n))
abbrev Forms := ∀ k, Omega B R k
abbrev scalar : Module ℂ (Forms B R) := inferInstance
attribute [local instance] scalar
def differential : Module.End ℂ (Forms B R) where
  toFun v k := match k with
    | 0 => 0
    | k+1 => d B R k (v k)
  map_add' u v := by
    funext k
    cases k
    · exact (zero_add _).symm
    exact map_add (d B R _) _ _
  map_smul' b v := by
    funext k
    cases k with
    | zero => exact (smul_zero b : b • (0 : Omega B R 0) = 0).symm
    | succ k =>
      change d B R k (b • v k) = b • d B R k (v k)
      rw [← IsScalarTower.algebraMap_smul R b,leibniz,IsScalarTower.algebraMap_apply ℂ B R,
        wedge_base,LinearMap.zero_apply,add_zero,← IsScalarTower.algebraMap_apply ℂ B R,IsScalarTower.algebraMap_smul]

theorem square (v : Forms B R) : differential B R (differential B R v) = 0 := by
  funext k
  obtain _|_|k := k
  · rfl
  · exact map_zero (d B R 0)
  exact d_squared B (v k)

abbrev total : System where
  E := Forms B R
  add := inferInstance
  scalar := scalar B R
  d := differential B R
  square := square B R
  ops := (unmarked (K := ℂ) (E := Forms B R) (differential B R) (square B R)).ops
  linear i := by cases i <;> rename_i i <;> exact Fin.elim0 i
abbrev absolute := total ℂ R

def mult : R →ₐ[ℂ] Module.End ℂ (Forms B R) := Algebra.lsmul ℂ ℂ (Forms B R)
variable (k : ℕ)
theorem rule : DeRham.Rule ℂ (DeRham.symbol B (A := R) (n := k)) where
  equal v _ _ := symbol_equal B v
  base v i a h := symbol_base B v i (algebraMap ℂ B a) (h.trans (IsScalarTower.algebraMap_apply ℂ B R a))
  sum := symbol_sum B
  mul := symbol_mul B

def forget : Omega ℂ R k →ₗ[R] Omega B R k := (rule B R k).descend
theorem forget_symbol (v : Word R k) : forget B R k (symbol ℂ v) = symbol B v :=
  (rule B R k).on_symbol _
theorem forget_sum (v : Raw R k) : forget B R k (project ℂ R k v) = project B R k v := by
  simp only [project_sum,map_sum,map_smul,forget_symbol]
theorem onto : Surjective (forget B R k) := fun y =>
  let ⟨v,hv⟩ := symbol_surj B y; ⟨_, (forget_sum B R k v).trans hv⟩
theorem forget_d (v : Omega ℂ R k) : forget B R (k+1) (d ℂ R k v) = d B R k (forget B R k v) := by
  obtain ⟨w,rfl⟩ := symbol_surj ℂ v
  simp only [project_sum,map_sum,map_smul,d_term,forget_symbol]
theorem forget_wedge (a : R) (v : Omega ℂ R k) :
    forget B R (k+1) (wedge ℂ a k v) = wedge B a k (forget B R k v) := by
  obtain ⟨w,rfl⟩ := symbol_surj ℂ v
  simp only [project_sum,map_sum,map_smul,wedge_apply,forget_symbol]

def reduce : Forms ℂ R →ₗ[R] Forms B R where
  toFun v k := forget B R k (v k)
  map_add' _ _ := funext fun k => map_add (forget B R k) _ _
  map_smul' _ _ := funext fun k => map_smul (forget B R k) _ _
def π : Map (absolute R) (total B R) where
  f := (reduce B R).restrictScalars ℂ
  chain v := by
    funext k; cases k
    · exact (map_zero (forget B R 0)).symm
    exact (forget_d B R _ _).symm
theorem surjective : Surjective (π B R).f := by
  intro v
  choose w hw using fun k => onto B R k (v k)
  exact ⟨w,funext hw⟩

end SharpPeriods.AlgebraicBundleRelative


end

/-! ## The ideal of horizontal differentials -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRelative

open AlgebraicBundleLine AlgebraicBundleGM DeRham
variable (B R : Type) [CommRing B] [Algebra ℂ B] [CommRing R] [Algebra ℂ R]
    [Algebra B R] [IsScalarTower ℂ B R] {n : ℕ} (D : Coframe.Coordinates ℂ B (Fin n))
attribute [local instance] scalar
abbrev embed := algebraMap B R
variable {B}
abbrev t (i) := embed B R (D.x i)
def wedge' (a : R) : Module.End R (Forms ℂ R) where
  toFun v k := match k with
    | 0 => 0
    | k+1 => wedge ℂ a k (v k)
  map_add' _ _ := by
    funext k;cases k
    · exact (zero_add _).symm
    exact map_add (wedge ℂ a _) _ _
  map_smul' c v := by
    funext k;cases k
    · exact (smul_zero c).symm
    exact map_smul (wedge ℂ a _) c _
abbrev ω (i : Fin n) : Module.End ℂ (absolute R).E := (wedge' R (t R D i)).restrictScalars ℂ

theorem killed (i v) : (π B R).f (ω R D i v) = 0 := by
  funext k
  cases k with
  | zero => exact map_zero (forget B R 0)
  | succ k =>
    change forget B R (k+1) (wedge ℂ (algebraMap B R (D.x i)) k (v k)) = 0
    rw [forget_wedge,wedge_base,LinearMap.zero_apply]

theorem d_raise (a : R) (v : Forms ℂ R) :
    (absolute R).d (wedge' R a v) = -wedge' R a ((absolute R).d v) := by
  funext k
  obtain _|_|k := k
  · exact neg_zero.symm
  · change d ℂ R 0 0 = -wedge ℂ a 0 0
    rw [map_zero,map_zero,neg_zero]
  have h := d_squared ℂ (a • v k)
  rw [leibniz,map_add,leibniz,d_squared,smul_zero,zero_add] at h
  exact eq_neg_of_add_eq_zero_right h

theorem wedge_expand (b : B) (k : ℕ) (v : Omega ℂ R k) :
    wedge ℂ (embed B R b) k v = ∑ i, wedge ℂ (t R D i) k ((embed B R (diff D i b)) • v) := by
  let M := Omega ℂ R (k+1)
  let u : Derivation ℂ R M := (LinearMap.applyₗ v).compDer (insertion ℂ R k)
  have e := D.rule (u.compAlgebraMap B) b
  simp only [map_smul]
  simp only [embed,IsScalarTower.algebraMap_smul]
  exact e

def horizontal (k : ℕ) : (Fin n → Omega ℂ R k) →ₗ[R] Omega ℂ R (k+1) where
  toFun u := ∑ i, wedge ℂ (t R D i) k (u i)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

def ideal : (k : ℕ) → Submodule R (Omega ℂ R k)
  | 0 => ⊥
  | k+1 => (horizontal R D k).range

theorem generated (k) (b : B) (z : Omega ℂ R k) : wedge ℂ (embed B R b) k z ∈ ideal R D (k+1) :=
  ⟨fun i => embed B R (diff D i b) • z,(wedge_expand R D b k z).symm⟩

omit [IsScalarTower ℂ B R] in
theorem raise (a : R) (k) (z : Omega ℂ R k) (h : z ∈ ideal R D k) :
    wedge ℂ a k z ∈ ideal R D (k+1) := by
  cases k with
  | zero => rw [show z = 0 from h,map_zero];exact Submodule.zero_mem _
  | succ k =>
    obtain ⟨u,rfl⟩ := h
    refine ⟨fun i => -wedge ℂ a k (u i),?_⟩
    change (∑ i,wedge ℂ (t R D i) (k+1) (-wedge ℂ a k (u i))) =
      wedge ℂ a (k+1) (∑ i,wedge ℂ (t R D i) k (u i))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left (basic_pair a _ _)).symm

end SharpPeriods.AlgebraicBundleRelative


end

/-! ## Exactness of projection to relative forms -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRelative

open AlgebraicBundleLine AlgebraicBundleGM DeRham
variable (B R : Type) [CommRing B] [Algebra ℂ B] [CommRing R] [Algebra ℂ R]
    [Algebra B R] [IsScalarTower ℂ B R] {n : ℕ} (D : Coframe.Coordinates ℂ B (Fin n))
attribute [local instance] scalar
variable {B}
theorem baseWord {k} (v : Word R k) (i : Fin k) (b : B) (hv : v i = embed B R b) :
    symbol ℂ v ∈ ideal R D k := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [← Fin.cons_self_tail v,← wedge_apply]
    cases i using Fin.cases with
    | zero => rw [hv];exact generated R D k b _
    | succ i => exact raise R D _ _ _ (ih (Fin.tail v) i hv)

abbrev strip (k : ℕ) := (ideal R D k).mkQ
theorem toRelative (k : ℕ) : Rule B (fun v : Word R k => strip R D k (symbol ℂ v)) where
  equal v i j h e := by rw [symbol_equal ℂ v h e,map_zero]
  base v i b h := (Submodule.Quotient.mk_eq_zero _).mpr (baseWord R D v i b h)
  sum v i b c := by rw [symbol_sum,map_add]
  mul v i b c := by rw [symbol_mul,map_add,map_smul,map_smul]

theorem restore (k) (v : Omega ℂ R k) :
    (toRelative R D k).descend (forget B R k v) = strip R D k v := by
  obtain ⟨w,rfl⟩ := symbol_surj ℂ v
  simp only [project_sum,map_sum,map_smul,forget_symbol,(toRelative R D k).on_symbol]

theorem kernel (v : (absolute R).E) (h : (π B R).f v = 0) :
    ∃ u, expand (ω R D) u = v := by
  have e k : forget B R k (v k) = 0 := congrFun h k
  have hu k : v k ∈ ideal R D k := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change strip R D k (v k) = 0
    rw [← restore,e,map_zero]
  have hb (k) : ∃ w, horizontal R D k w = v (k+1) := hu (k+1)
  choose w hw using hb
  refine ⟨fun i k => w k i,?_⟩
  change (∑ i, wedge' R (t R D i) (fun k => w k i)) = v
  funext k;rw [Finset.sum_apply]
  cases k with
  | zero =>
    change ∑ _i : Fin n, (0 : Omega ℂ R 0) = _
    exact Finset.sum_const_zero.trans (show v 0 = 0 from hu 0).symm
  | succ k => exact hw k

end SharpPeriods.AlgebraicBundleRelative
