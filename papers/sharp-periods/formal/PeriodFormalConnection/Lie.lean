module

public import PeriodHomotopy.Insertion
public import PeriodHomotopy.Cartan

@[expose] public section

/-! # Lifts of vector fields to a relative ambient algebra -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.DeRham
open scoped Classical
namespace SharpPeriods.FormalConnection

variable {K : Type} [CommRing K] [Algebra ℂ K]
    (τ : Derivation ℂ K K) (A : Type) [CommRing A] [Algebra K A]

/-- A derivation of the ambient algebra above a base vector field.
It need not preserve the ideal of completion. -/
structure Lift where
  rate : A →+ A
  product : ∀ x y, rate (x*y) = x * rate y + y * rate x
  base : ∀ c, rate (algebraMap K A c) = algebraMap K A (τ c)

namespace Lift

variable {τ A} (F : Lift τ A) (n : ℕ)

theorem one : F.rate 1 = 0 := by
  rw [← map_one (algebraMap K A),F.base,τ.map_one_eq_zero,map_zero]

/-- The first-order jet module with the Leibniz action of scalars. -/
def Jet (_ : Lift τ A) (n : ℕ) := Omega K A n × Omega K A n

instance : AddCommGroup (F.Jet n) := inferInstanceAs <| AddCommGroup (Omega K A n × Omega K A n)

instance : SMul A (F.Jet n) := ⟨fun a x => (a • x.1,F.rate a • x.1 + a • x.2)⟩

variable {n} (a b : A) (x y : F.Jet n)

theorem value_zero : (0 : F.Jet n).1 = 0 := rfl
theorem speed_zero : (0 : F.Jet n).2 = 0 := rfl
theorem value_add : (x+y).1 = x.1+y.1 := rfl
theorem speed_add : (x+y).2 = x.2+y.2 := rfl
theorem value_smul : (a • x).1 = a • x.1 := rfl
theorem speed_smul : (a • x).2 = F.rate a • x.1 + a • x.2 := rfl

instance : Module A (F.Jet n) where
  one_smul u := by
    refine Prod.ext ?_ ?_
    · simp only [value_smul,one_smul]
    simp only [speed_smul,one,zero_smul,one_smul,zero_add]
  mul_smul a b u := by
    refine Prod.ext ?_ ?_
    · simp only [value_smul,mul_smul]
    simp only [speed_smul,value_smul,product,add_smul,smul_add,mul_smul]
    rw [smul_comm b]
    abel
  smul_add a u v := by
    refine Prod.ext ?_ ?_
    · simp only [value_smul,value_add,smul_add]
    simp only [speed_smul,value_add,speed_add,smul_add]
    abel
  smul_zero a := by
    refine Prod.ext ?_ ?_
    · simp only [value_smul,value_zero,smul_zero]
    simp only [speed_smul,value_zero,speed_zero,smul_zero,add_zero]
  add_smul a b u := by
    refine Prod.ext ?_ ?_
    · simp only [value_smul,value_add,add_smul]
    simp only [speed_smul,speed_add,map_add,add_smul]
    abel
  zero_smul u := by
    refine Prod.ext ?_ ?_
    · simp only [value_smul,value_zero,zero_smul]
    simp only [speed_smul,speed_zero,map_zero,zero_smul,add_zero]

end Lift
end SharpPeriods.FormalConnection


end

/-! # Exterior multiplication on the jet module -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.DeRham
open scoped Classical
namespace SharpPeriods.FormalConnection.Lift

variable {K A : Type} [CommRing K] [Algebra ℂ K] [CommRing A] [Algebra K A]
    {τ : Derivation ℂ K K} (F : Lift τ A) (a b : A) (n : ℕ)

def times (x : F.Jet n) : F.Jet (n+1) := (wedge K a n x.1, wedge K (F.rate a) n x.1 + wedge K a n x.2)

theorem times_value (x : F.Jet n) : (F.times a n x).1 = wedge K a n x.1 := rfl
theorem times_speed (x : F.Jet n) : (F.times a n x).2 = wedge K (F.rate a) n x.1 + wedge K a n x.2 := rfl

def step : F.Jet n →ₗ[A] F.Jet (n+1) where
  toFun := F.times a n
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · simp only [times_value,value_add,map_add]
    simp only [times_speed,value_add,speed_add,map_add]
    abel
  map_smul' c x := by
    refine Prod.ext ?_ ?_
    · simp only [times_value,value_smul,map_smul,RingHom.id_apply]
    simp only [times_value,times_speed,speed_smul,value_smul,map_smul,map_add,smul_add,RingHom.id_apply]
    abel

theorem fst (x : F.Jet n) : (F.step a n x).1 = wedge K a n x.1 := rfl
theorem snd (x : F.Jet n) : (F.step a n x).2 = wedge K (F.rate a) n x.1 + wedge K a n x.2 := rfl

theorem step_base (c : K) : F.step (algebraMap K A c) n = 0 := by
  refine LinearMap.ext fun x => Prod.ext ?_ ?_
  · simp only [fst,wedge_base,LinearMap.zero_apply,value_zero]
  simp only [snd,F.base,wedge_base,LinearMap.zero_apply,zero_add,speed_zero]

theorem step_add : F.step (a+b) n = F.step a n + F.step b n := by
  refine LinearMap.ext fun x => Prod.ext ?_ ?_
  · simp only [LinearMap.add_apply,value_add,fst,wedge_add]
  simp only [LinearMap.add_apply,speed_add,snd,map_add,wedge_add]
  abel

theorem step_mul : F.step (a*b) n = a • F.step b n + b • F.step a n := by
  refine LinearMap.ext fun x => Prod.ext ?_ ?_
  · simp only [LinearMap.add_apply,LinearMap.smul_apply,value_add,value_smul,fst,wedge_mul]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,speed_add,speed_smul,snd,fst,product,wedge_add,wedge_mul,smul_add]
  abel

theorem square (x : F.Jet n) : F.step a (n+1) (F.step a n x) = 0 := by
  refine Prod.ext ?_ ?_
  · exact basic_square _ _
  simp only [snd,fst,map_add,basic_square,add_zero,speed_zero]
  exact basic_pair _ _ _

theorem pair (x : F.Jet n) : F.step a (n+1) (F.step b n x) + F.step b (n+1) (F.step a n x) = 0 := by
  have h := F.square (a+b) n x
  simp only [step_add,LinearMap.add_apply,map_add,square,zero_add,add_zero] at h
  exact (add_comm ..).trans h

end SharpPeriods.FormalConnection.Lift


end

/-! # The Lie derivative on relative Kähler differential forms -/

noncomputable section
set_option autoImplicit false
open Function SharpPeriods.DeRham
open scoped Classical
namespace SharpPeriods.FormalConnection.Lift

variable {K A : Type} [CommRing K] [Algebra ℂ K] [CommRing A] [Algebra K A]
    {τ : Derivation ℂ K K} (F : Lift τ A) {n : ℕ}

def stack : (n : ℕ) → Word A n → F.Jet n
  | 0, _ => (symbol K Fin.elim0,0)
  | n+1, v => F.step (v 0) n (stack n (Fin.tail v))

theorem stack_base (v : Word A n) (i : Fin n) (b : K) (h : v i = algebraMap K A b) : F.stack n v = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [stack]
    cases i using Fin.cases with
    | zero => rw [h,step_base,LinearMap.zero_apply]
    | succ i => rw [ih (Fin.tail v) i h,map_zero]

theorem stack_add (v : Word A n) (i : Fin n) (u w : A) :
    F.stack n (update v i (u+w)) = F.stack n (update v i u) + F.stack n (update v i w) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp only [stack,update_self,Fin.tail_update_zero,step_add,LinearMap.add_apply]
    | succ i => simp only [stack,update_of_ne (Fin.succ_ne_zero i).symm,Fin.tail_update_succ,ih,map_add]

theorem stack_mul (v : Word A n) (i : Fin n) (u w : A) :
    F.stack n (update v i (u*w)) =
      u • F.stack n (update v i w) + w • F.stack n (update v i u) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp only [stack,update_self,Fin.tail_update_zero,step_mul,LinearMap.smul_apply,LinearMap.add_apply]
    | succ i => simp only [stack,update_of_ne (Fin.succ_ne_zero i).symm,Fin.tail_update_succ,ih,map_add,map_smul]

theorem stack_annul (v : Word A n) (i : Fin n) : F.step (v i) n (F.stack n v) = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [stack]
    cases i using Fin.cases with
    | zero => exact F.square ..
    | succ i =>
      have h := F.pair (v i.succ) (v 0) n (F.stack n (Fin.tail v))
      have hi : F.step (v i.succ) n (F.stack n (Fin.tail v)) = 0 := ih (Fin.tail v) i
      rwa [hi,map_zero,add_zero] at h

theorem stack_equal (v : Word A n) (i j : Fin n) (he : v i = v j) (hi : i ≠ j) : F.stack n v = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [stack]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hi rfl).elim
      | succ j => rw [he]; exact F.stack_annul (Fin.tail v) j
    | succ i =>
      cases j using Fin.cases with
      | zero => rw [← he]; exact F.stack_annul (Fin.tail v) i
      | succ j => rw [ih (Fin.tail v) i j he (by simpa using hi),map_zero]

theorem stack_fst (v : Word A n) : (F.stack n v).1 = symbol K v := by
  induction n with
  | zero => exact congrArg (symbol K) (Subsingleton.elim Fin.elim0 v)
  | succ n ih => rw [stack,fst,ih,wedge_apply,Fin.cons_self_tail]

theorem rule : Rule K (F.stack n) := ⟨F.stack_equal,F.stack_base,F.stack_add,F.stack_mul⟩

def j (n : ℕ) : Omega K A n →ₗ[A] F.Jet n := F.rule.descend

theorem j_symbol (v : Word A n) : F.j n (symbol K v) = F.stack n v := F.rule.on_symbol v

theorem value (x : Omega K A n) : (F.j n x).1 = x := by
  induction x using Homotopy.induction with
  | h a v => rw [map_smul,value_smul,j_symbol,stack_fst]
  | hadd x y hx hy => rw [map_add,value_add,hx,hy]

def lie (n : ℕ) : Omega K A n →+ Omega K A n where
  toFun x := (F.j n x).2
  map_zero' := congrArg Prod.snd (F.j n).map_zero
  map_add' x y := congrArg Prod.snd ((F.j n).map_add x y)

theorem lie_scale (a : A) (x : Omega K A n) :
    F.lie n (a • x) = F.rate a • x + a • F.lie n x := by
  change (F.j n (a • x)).2 = _
  rw [map_smul,speed_smul,value]
  rfl

theorem lie_symbol (v : Word A n) : F.lie n (symbol K v) = (F.stack n v).2 :=
  congrArg Prod.snd (F.j_symbol v)

theorem lie_nil (v : Word A 0) : F.lie 0 (symbol K v) = 0 := F.lie_symbol v

theorem lie_cons (a : A) (v : Word A n) : F.lie (n+1) (symbol K (Fin.cons a v)) =
    wedge K (F.rate a) n (symbol K v) + wedge K a n (F.lie n (symbol K v)) := by
  rw [lie_symbol,stack,Fin.cons_zero,Fin.tail_cons,snd,stack_fst,lie_symbol]

theorem lie_wedge (b : A) (x : Omega K A n) : F.lie (n+1) (wedge K b n x) =
    wedge K (F.rate b) n x + wedge K b n (F.lie n x) := by
  induction x using Homotopy.induction with
  | h a v =>
    simp only [map_smul,lie_scale,map_add,smul_add,wedge_apply,lie_cons]
    abel
  | hadd x y hx hy => simp only [map_add,hx,hy];abel

end SharpPeriods.FormalConnection.Lift


end

/-! # The Lie derivative commutes with relative exterior differentiation -/

noncomputable section
set_option autoImplicit false
open Function SharpPeriods.DeRham
open scoped Classical
namespace SharpPeriods.FormalConnection.Lift

variable {K A : Type} [CommRing K] [Algebra ℂ K] [CommRing A] [Algebra K A]
    {τ : Derivation ℂ K K} (F : Lift τ A) {n : ℕ}

theorem lie_leibniz (c : K) (x : Omega K A n) : F.lie n (c • x) = τ c • x + c • F.lie n x := by
  simpa only [F.base,IsScalarTower.algebraMap_smul] using F.lie_scale (algebraMap K A c) x

theorem d_word (v : Word A n) : d K A n (F.lie n (symbol K v)) = 0 := by
  induction n with
  | zero => rw [lie_nil,map_zero]
  | succ n ih =>
    rw [← Fin.cons_self_tail v,lie_cons,map_add,Homotopy.d_wedge,Homotopy.d_wedge,ih,d_symbol]
    simp only [map_zero,neg_zero,zero_add]

theorem lie_d (x : Omega K A n) : F.lie (n+1) (d K A n x) = d K A n (F.lie n x) := by
  induction x using Homotopy.induction with
  | h a v => simp only [leibniz,d_symbol,smul_zero,zero_add,lie_wedge,lie_scale,map_add,d_word]
  | hadd x y hx hy => simp only [map_add,hx,hy]

/-- A derivation of the graded module is determined by its action
on scalars, the empty word and exterior multiplication. -/
theorem characterize (u : ∀ n, Omega K A n →+ Omega K A n)
    (he : ∀ v, u 0 (symbol K v) = 0)
    (hs : ∀ n a x, u n (a • x) = F.rate a • x + a • u n x)
    (hw : ∀ n a x, u (n+1) (wedge K a n x) = wedge K (F.rate a) n x + wedge K a n (u n x))
    (x : Omega K A n) : F.lie n x = u n x := by
  have ha (q : ℕ) (w : Word A q) : F.lie q (symbol K w) = u q (symbol K w) := by
    induction q with
    | zero => rw [lie_nil,he]
    | succ q ih => rw [← Fin.cons_self_tail w,← wedge_apply,lie_wedge,hw,ih]
  induction x using Homotopy.induction with
  | h a v => rw [lie_scale,hs,ha]
  | hadd x y hx hy => rw [map_add,map_add,hx,hy]

end SharpPeriods.FormalConnection.Lift
