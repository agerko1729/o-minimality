module

public import PeriodHomotopy.Insertion
public import PeriodHomotopy.Curve

@[expose] public section

/-!
# Linear and bilinear operations on relative forms
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.DeRham
open scoped Classical

namespace SharpPeriods.Homotopy

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {n : ℕ}

theorem induction {Q : Omega K A n → Prop} (h : ∀ (a : A) v, Q (a • symbol K v))
    (hadd : ∀ x y, Q x → Q y → Q (x+y)) (ω : Omega K A n) : Q ω := by
  obtain ⟨z,rfl⟩ := symbol_surj K ω
  rw [project_sum]
  have hs (s : Finset (Word A n)) : Q (∑ v ∈ s, z v • symbol K v) := by
    induction s using Finset.induction_on with
    | empty => simpa using h 0 0
    | insert w s hn ih => rw [Finset.sum_insert hn]; exact hadd _ _ (h _ _) ih
  exact hs _

theorem d_wedge (b : A) (x : Omega K A n) : d K A (n+1) (wedge K b n x) = -wedge K b (n+1) (d K A n x) := by
  induction x using induction with
  | h a v =>
    rw [map_smul,leibniz,leibniz,wedge_apply,d_symbol,d_symbol,smul_zero,smul_zero,zero_add,zero_add,← wedge_apply]
    exact eq_neg_of_add_eq_zero_left (basic_pair a b _)
  | hadd x y hx hy => simp only [map_add,hx,hy,neg_add]

variable (K A)

def up : (n : ℕ) → Omega K A n.pred →+ Omega K A n
  | 0 => 0
  | n+1 => d K A n

theorem up_scale (c : A) (z : Omega K A n.pred) : up K A n (c • z) = c • up K A n z + raise K c n z := by
  cases n with
  | zero => simp [up,raise]
  | succ n => exact leibniz K c z

theorem d_raise (b : A) (x : Omega K A n.pred) :
    d K A n (raise K b n x) = -wedge K b n (up K A n x) := by
  cases n with
  | zero => simp [raise,up]
  | succ n => exact d_wedge b x

variable (n) [Algebra ℂ K] [Algebra ℂ A] [IsScalarTower ℂ K A]

def upward : Omega K A n.pred →ₗ[ℂ] Omega K A n where
  toFun := up K A n
  map_add' := (up K A n).map_add
  map_smul' b x := by
    rw [RingHom.id_apply,← IsScalarTower.algebraMap_smul A b x,up_scale,IsScalarTower.algebraMap_smul,
      IsScalarTower.algebraMap_apply ℂ K A,raise_base,LinearMap.zero_apply,add_zero]

def multiply : A →ₗ[ℂ] Omega K A n →ₗ[ℂ] Omega K A n :=
  LinearMap.mk₂ ℂ (· • ·) (fun _ _ _ => add_smul ..) (fun _ _ _ => smul_assoc ..)
    (fun _ _ _ => smul_add ..) (fun _ _ _ => smul_comm ..)

def prepend : A →ₗ[ℂ] Omega K A n.pred →ₗ[ℂ] Omega K A n :=
  LinearMap.mk₂ ℂ (fun b x => raise K b n x)
    (fun _ _ _ => by rw [raise_add,LinearMap.add_apply])
    (fun b c x => by
      rw [Algebra.smul_def,raise_mul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
        IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_apply ℂ K A,raise_base,LinearMap.zero_apply,smul_zero,add_zero])
    (fun _ _ _ => map_add _ _ _) (fun b c x => ((raise K c n).restrictScalars ℂ).map_smul b x)

end SharpPeriods.Homotopy

end

/-!
## Moving algebra maps
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.DeRham
open scoped Classical

namespace SharpPeriods.Homotopy

variable (K A B : Type) [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] [Algebra ℂ B]

structure Motion where
  point : ℝ → A →ₐ[K] B
  varies : ∀ x, ∃ y, Curve (fun t => point t x) y

namespace Motion

variable {K A B} (F : Motion K A B) (x y : A)

def speed (x : A) : ℝ → B := (F.varies x).choose

theorem curve : Curve (fun t => F.point t x) (F.speed x) := (F.varies x).choose_spec

theorem zero : F.speed 0 = fun _ => 0 := by
  refine (F.curve 0).unique ?_
  simpa only [map_zero] using Curve.const (0:B)

theorem base (c : K) : F.speed (algebraMap K A c) = fun _ => 0 := by
  refine (F.curve _).unique ?_
  simpa only [AlgHom.commutes] using Curve.const (algebraMap K B c)

theorem add : F.speed (x+y) = fun t => F.speed x t + F.speed y t := by
  refine (F.curve _).unique ?_
  simpa only [map_add] using (F.curve x).add (F.curve y)

theorem mul : F.speed (x*y) = fun t => F.point t x * F.speed y t + F.point t y * F.speed x t := by
  refine (F.curve _).unique ?_
  have h := (F.curve x).bilinear (F.curve y) (LinearMap.mul ℂ B)
  change Curve (fun t => F.point t x * F.point t y)
    (fun t => F.speed x t * F.point t y + F.point t x * F.speed y t) at h
  simpa only [map_mul,add_comm,mul_comm] using h

def tangent (t : ℝ) : Tangent K A B where
  point := F.point t
  rate := { toFun := fun x => F.speed x t
            map_zero' := congrFun F.zero t
            map_add' x y := congrFun (F.add x y) t }
  base c := congrFun (F.base c) t
  product x y := congrFun (F.mul x y) t

def contraction (n : ℕ) (x : Omega K A n) (t : ℝ) := (F.tangent t).interior n x

def transport (n : ℕ) (x : Omega K A n) (t : ℝ) := pull (F.point t) n x

variable {n : ℕ}

theorem contract_cons (v : Word A n) (t : ℝ) :
    F.contraction (n+1) (symbol K (Fin.cons x v)) t =
      F.speed x t • F.transport n (symbol K v) t - raise K (F.point t x) n (F.contraction n (symbol K v) t) := by
  unfold contraction transport
  rw [Tangent.interior_cons,pull_symbol]
  rfl

theorem transport_cons (v : Word A n) (t : ℝ) :
    F.transport (n+1) (symbol K (Fin.cons x v)) t = wedge K (F.point t x) n (F.transport n (symbol K v) t) := by
  unfold transport
  rw [pull_symbol,pull_symbol,map_cons,wedge_apply]

theorem contract_scale (u : Omega K A n) (t : ℝ) :
    F.contraction n (x • u) t = F.point t x • F.contraction n u t := (F.tangent t).interior_scale x u

theorem transport_scale (u : Omega K A n) (t : ℝ) :
    F.transport n (x • u) t = F.point t x • F.transport n u t := pull_smul _ _ _ _

end Motion
end SharpPeriods.Homotopy

end

/-!
## Cartan's formula on symbols

For a varying wedge of exact forms the
derivative is the exterior differential of
the contraction.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.DeRham
open scoped Classical

namespace SharpPeriods.Homotopy.Motion

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] [Algebra ℂ B]
    (F : Motion K A B) {n : ℕ}

def variation (n : ℕ) (u : Omega K A n) (t : ℝ) := up K B n (F.contraction n u t)

theorem variation_cons (a : A) (v : Word A n) (t : ℝ) :
    F.variation (n+1) (symbol K (Fin.cons a v)) t =
      wedge K (F.speed a t) n (F.transport n (symbol K v) t) +
        wedge K (F.point t a) n (F.variation n (symbol K v) t) := by
  have hz : d K B n (F.transport n (symbol K v) t) = 0 := by
    rw [transport,pull_symbol,d_symbol]
  change d K B n (F.contraction (n+1) (symbol K (Fin.cons a v)) t) = _
  rw [contract_cons,map_sub,leibniz,hz,smul_zero,zero_add,d_raise,sub_neg_eq_add]
  rfl

theorem transport_empty (v : Word A 0) : F.transport 0 (symbol K v) = fun _ => symbol K Fin.elim0 := by
  funext t
  rw [transport,pull_symbol,Subsingleton.elim ((F.point t) ∘ v) Fin.elim0]

theorem contraction_empty (v : Word A 0) : F.contraction 0 (symbol K v) = fun _ => 0 := by
  funext t
  rw [contraction,Tangent.interior_symbol]
  rfl

variable [Algebra ℂ K] [IsScalarTower ℂ K B]

theorem word (v : Word A n) : Curve (F.transport n (symbol K v)) (F.variation n (symbol K v)) ∧
    Track (F.contraction n (symbol K v)) := by
  induction n with
  | zero =>
    rw [transport_empty,contraction_empty]
    exact ⟨Curve.const _,Track.const _⟩
  | succ n ih =>
    generalize he : v 0 = a
    generalize hy : Fin.tail v = w
    have hv : v = Fin.cons a w := by rw [← he,← hy,Fin.cons_self_tail]
    rw [hv]
    obtain ⟨hu,hv⟩ := ih w
    let ha := F.curve a
    constructor
    · rw [funext (F.transport_cons a w),funext (F.variation_cons a w)]
      exact ha.bilinear hu (prepend K B (n+1))
    rw [funext (F.contract_cons a w)]
    exact (ha.rate.bilinear hu.track (multiply K B n)).sub (ha.track.bilinear hv (prepend K B n))

end SharpPeriods.Homotopy.Motion

end

/-!
## Cartan's formula for a moving algebra homomorphism
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.DeRham
open scoped Classical

namespace SharpPeriods.Homotopy.Motion

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] [Algebra ℂ B]
    (F : Motion K A B) {n : ℕ}

def slope (n : ℕ) (u : Omega K A n) (t : ℝ) := F.variation n u t + (show Omega K B n from F.contraction (n+1) (d K A n u) t)

theorem slope_term (a : A) (v : Word A n) (t : ℝ) :
    F.slope n (a • symbol K v) t =
      F.speed a t • F.transport n (symbol K v) t + F.point t a • F.variation n (symbol K v) t := by
  unfold slope variation
  rw [contract_scale,up_scale,d_term,contract_cons]
  exact (by intros; abel : ∀ x y z : Omega K B n, x+y+(z-y) = z+x) _ _ _

theorem add_contraction (u v : Omega K A n) :
    F.contraction n (u+v) = fun t => F.contraction n u t + F.contraction n v t :=
  funext (fun t => ((F.tangent t).interior n).map_add _ _)

theorem add_transport (u v : Omega K A n) :
    F.transport n (u+v) = fun t => F.transport n u t + F.transport n v t :=
  funext (fun t => (pull (F.point t) n).map_add _ _)

theorem add_slope (u v : Omega K A n) :
    F.slope n (u+v) = fun t => F.slope n u t + F.slope n v t := by
  funext t
  simp only [slope,variation,contraction,map_add]
  exact add_add_add_comm ..

variable [Algebra ℂ K] [IsScalarTower ℂ K B]

theorem cartan (u : Omega K A n) : Curve (F.transport n u) (F.slope n u) ∧ Track (F.contraction n u) := by
  induction u using Homotopy.induction with
  | h a v =>
    rw [funext (F.transport_scale a _),funext (F.slope_term a v),funext (F.contract_scale a _)]
    exact ⟨(F.curve a).bilinear (F.word v).1 (multiply K B n),
      (F.curve a).track.bilinear (F.word v).2 (multiply K B n.pred)⟩
  | hadd x y hx hy =>
    rw [add_transport,add_slope,add_contraction]
    exact ⟨hx.1.add hy.1,hx.2.add hy.2⟩

def operator (n : ℕ) : Omega K A n →+ Omega K B n.pred where
  toFun u := (F.cartan u).2.integral
  map_zero' := by
    refine (F.cartan 0).2.moment.unique ?_
    have he : F.contraction n 0 = fun _ => 0 := funext fun t => ((F.tangent t).interior n).map_zero
    rw [he]
    exact Moment.zero
  map_add' x y := by
    refine (F.cartan _).2.moment.unique ?_
    rw [add_contraction]
    exact (F.cartan x).2.sum_moments (F.cartan y).2 (F.cartan x).2.moment (F.cartan y).2.moment

theorem moment (u : Omega K A n) : Moment (F.contraction n u) (F.operator n u) := (F.cartan _).2.moment

theorem finite (u : Omega K A n) :
    pull (F.point 1) n u - pull (F.point 0) n u = up K B n (F.operator n u) + (show Omega K B n from F.operator (n+1) (d K A n u)) := by
  refine (F.cartan u).1.endpoints.unique ?_
  exact ((F.cartan u).2.map (upward K B n)).sum_moments (F.cartan _).2
    ((F.moment u).map (upward K B n)) (F.moment _)

theorem scale (u : Omega K A n) (a : K) :
    F.operator n ((algebraMap K A a) • u) = (algebraMap K B a) • F.operator n u := by
  refine (F.moment _).unique ?_
  simp only [funext (F.contract_scale _ _),AlgHom.commutes]
  exact (F.moment u).map (multiply K B n.pred (algebraMap K B a))

end SharpPeriods.Homotopy.Motion