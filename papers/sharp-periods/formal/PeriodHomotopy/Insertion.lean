module

public import PeriodDeRham

@[expose] public section

/-!
# Contraction along a moving algebra homomorphism

The tangent is a derivation with coefficients in
the target ring. The first component of the
operator is pullback and the second is
contraction along this derivation.
-/

noncomputable section

set_option autoImplicit false

open Function SharpPeriods.DeRham
open scoped Classical

namespace SharpPeriods.Homotopy

variable (K A B : Type) [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

structure Tangent where
  point : A →ₐ[K] B
  rate : A →+ B
  base : ∀ c, rate (algebraMap K A c) = 0
  product : ∀ x y, rate (x*y) = point x * rate y + point y * rate x

abbrev Twin (n : ℕ) := Omega K B n × Omega K B n.pred

variable {A B}

def raise (b : B) : (n : ℕ) → Omega K B n.pred →ₗ[B] Omega K B n
  | 0 => 0
  | n+1 => wedge K b n

theorem raise_add (a b : B) (n : ℕ) : raise K (a+b) n = raise K a n + raise K b n := by
  cases n with
  | zero => simp [raise]
  | succ n => exact wedge_add K B n a b

theorem raise_mul (a b : B) (n : ℕ) : raise K (a*b) n = a • raise K b n + b • raise K a n := by
  cases n with
  | zero => exact (by rw [smul_zero,smul_zero,add_zero] : (0 : Omega K B 0 →ₗ[B] Omega K B 0) = a • 0 + b • 0)
  | succ n => exact wedge_mul K B n a b

theorem raise_base (a : K) (n : ℕ) : raise K (algebraMap K B a) n = 0 := by
  cases n with
  | zero => rfl
  | succ n => exact wedge_base K B n a

theorem raise_square (a : B) (n : ℕ) (x : Omega K B n.pred) : wedge K a n (raise K a n x) = 0 := by
  cases n with
  | zero => simp [raise]
  | succ n => exact basic_square a x

namespace Tangent

variable {K} (F : Tangent K A B) (a b : A) (n : ℕ)

def step : Twin K B n →ₗ[B] Twin K B (n+1) :=
  ((wedge K (F.point a) n).comp (LinearMap.fst ..)).prod
    (F.rate a • LinearMap.fst .. - (raise K (F.point a) n).comp (LinearMap.snd ..))

theorem fst (x : Twin K B n) : (F.step a n x).1 = wedge K (F.point a) n x.1 := rfl

theorem snd (x : Twin K B n) : (F.step a n x).2 = F.rate a • x.1 - raise K (F.point a) n x.2 := rfl

theorem step_base (c : K) : F.step (algebraMap K A c) n = 0 := by
  refine LinearMap.ext fun x => Prod.ext ?_ ?_
  · simp only [fst,AlgHom.commutes,wedge_base,LinearMap.zero_apply,Prod.fst_zero]
  simp only [snd,F.base,AlgHom.commutes,raise_base,zero_smul,LinearMap.zero_apply,sub_zero,Prod.snd_zero]

theorem step_add : F.step (a+b) n = F.step a n + F.step b n := by
  refine LinearMap.ext fun x => Prod.ext ?_ ?_
  · simp only [LinearMap.add_apply,Prod.fst_add,fst,map_add,wedge_add]
  simp only [LinearMap.add_apply,Prod.snd_add,snd,map_add,raise_add,add_smul]
  exact add_sub_add_comm ..

theorem step_mul : F.step (a*b) n = F.point a • F.step b n + F.point b • F.step a n := by
  refine LinearMap.ext fun x => Prod.ext ?_ ?_
  · simp only [LinearMap.add_apply,LinearMap.smul_apply,Prod.fst_add,Prod.smul_fst,fst,map_mul,wedge_mul]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Prod.snd_add,Prod.smul_snd,snd,map_mul,F.product,raise_mul,
    add_smul,mul_smul,smul_sub]
  exact add_sub_add_comm ..

theorem square (x : Twin K B n) : F.step a (n+1) (F.step a n x) = 0 := by
  refine Prod.ext ?_ ?_
  · exact basic_square _ _
  change F.rate a • wedge K (F.point a) n x.1 -
    wedge K (F.point a) n (F.rate a • x.1 - raise K (F.point a) n x.2) = 0
  rw [map_sub,map_smul,raise_square,sub_zero,sub_self]

theorem pair (x : Twin K B n) : F.step a (n+1) (F.step b n x) + F.step b (n+1) (F.step a n x) = 0 := by
  have h := F.square (a+b) n x
  simp only [step_add,LinearMap.add_apply,map_add,square,zero_add,add_zero] at h
  exact (add_comm ..).trans h

end Tangent
end SharpPeriods.Homotopy

end

/-!
## Pullback and contraction on words

The alternating derivation identities give an
operator on genuine Kähler differential forms.
-/

noncomputable section

set_option autoImplicit false

open Function SharpPeriods.DeRham
open scoped Classical

namespace SharpPeriods.Homotopy.Tangent

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (F : Tangent K A B) {n : ℕ}

def stack : (n : ℕ) → Word A n → Twin K B n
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
      F.point u • F.stack n (update v i w) + F.point w • F.stack n (update v i u) := by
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

theorem stack_fst (v : Word A n) : (F.stack n v).1 = symbol K (F.point ∘ v) := by
  induction n with
  | zero => exact congrArg (symbol K) (Subsingleton.elim (Fin.elim0 : Word B 0) (F.point ∘ v))
  | succ n ih =>
    rw [stack,fst,ih,wedge_apply,← map_cons,Fin.cons_self_tail]

theorem rule : letI := Module.compHom (Twin K B n) F.point.toRingHom
    Rule K (F.stack n) := by
  let _ := Module.compHom (Twin K B n) F.point.toRingHom
  exact ⟨F.stack_equal,F.stack_base,F.stack_add,F.stack_mul⟩

def lift (n : ℕ) : Omega K A n →+ Twin K B n :=
  letI := Module.compHom (Twin K B n) F.point.toRingHom
  F.rule.descend.toAddMonoidHom

theorem lift_symbol (v : Word A n) : F.lift n (symbol K v) = F.stack n v := by
  let _ := Module.compHom (Twin K B n) F.point.toRingHom
  exact F.rule.on_symbol v

theorem lift_scale (a : A) (u : Omega K A n) : F.lift n (a • u) = F.point a • F.lift n u := by
  let _ := Module.compHom (Twin K B n) F.point.toRingHom
  exact F.rule.descend.map_smul a u

def interior (n : ℕ) : Omega K A n →+ Omega K B n.pred :=
  (LinearMap.snd B _ _).toAddMonoidHom.comp (F.lift n)

theorem interior_scale (a : A) (u : Omega K A n) :
    F.interior n (a • u) = F.point a • F.interior n u := congrArg Prod.snd (F.lift_scale a u)

theorem interior_symbol (v : Word A n) : F.interior n (symbol K v) = (F.stack n v).2 :=
  congrArg Prod.snd (F.lift_symbol v)

theorem interior_cons (a : A) (v : Word A n) : F.interior (n+1) (symbol K (Fin.cons a v)) =
    F.rate a • symbol K (F.point ∘ v) - raise K (F.point a) n (F.interior n (symbol K v)) := by
  rw [interior_symbol,stack,Fin.cons_zero,Fin.tail_cons,snd,stack_fst,interior_symbol]

end SharpPeriods.Homotopy.Tangent