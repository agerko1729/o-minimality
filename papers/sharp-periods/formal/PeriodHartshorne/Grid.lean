module

public import PeriodHartshorne.Reduction
public import PeriodDiagramAtlas
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
# Differential monomials in complex coordinates

A list of complex-valued linear maps on a real space
defines a real alternating form. Its value is the
complex determinant with the readings along rows.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles
open scoped Classical

namespace SharpPeriods.Hartshorne

variable {n m : ℕ}

def det (n : ℕ) : (Fin n → ℂ) [⋀^Fin n]→L[ℂ] ℂ where
  toAlternatingMap := Matrix.detRowAlternating
  cont := continuous_id.matrix_det

abbrev Reading (m : ℕ) := RealSpace m →L[ℝ] ℂ

def volume (D : Fin n → Reading m) : Form n m ℂ :=
  ((det n).restrictScalars ℝ).compContinuousLinearMap (ContinuousLinearMap.pi D)

theorem volume_eq (D : Fin n → Reading m) (v : Fin n → RealSpace m) :
    volume D v = (Matrix.of (fun i j => D i (v j))).det :=
  Matrix.det_transpose _

theorem expand (a : Reading m) (D : Fin n → Reading m) (v : Fin (n+1) → RealSpace m) :
    volume (Fin.cons a D) v =
      ∑ i : Fin (n+1), (-1:ℂ)^i.val * a (v i) * volume D (i.removeNth v) := by
  rw [volume_eq,Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [volume_eq]
  rfl

def term (a : Reading m) (D : Fin n → Reading m) : RealSpace m →ₗ[ℝ] Form n m ℂ where
  toFun x := a x • volume D
  map_add' x y := by rw [map_add,add_smul]
  map_smul' r x := by rw [map_smul,smul_assoc]; rfl

theorem term_apply (a : Reading m) (D : Fin n → Reading m) (x : RealSpace m) (v : Fin n → RealSpace m) :
    term a D x v = a x * volume D v := rfl

def axis (v : Fin n → RealSpace m) : Form n m ℂ →ₗ[ℝ] ℂ where
  toFun g := g v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem linear_d (L : RealSpace m →ₗ[ℝ] Form n m ℂ) (x : RealSpace m) (v : Fin (n+1) → RealSpace m) :
    extDeriv L x v = ∑ i : Fin (n+1), (-1:ℂ)^i.val * L (v i) (i.removeNth v) := by
  have hd : DifferentiableAt ℝ L x := L.toContinuousLinearMap.differentiableAt
  rw [extDeriv_apply hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  let f := ((axis (i.removeNth v)).comp L).toContinuousLinearMap
  have he : fderiv ℝ (fun y => L y (i.removeNth v)) x = f := f.fderiv
  rw [he,← Int.cast_smul_eq_zsmul ℂ,Int.cast_pow,Int.cast_neg,Int.cast_one,smul_eq_mul]
  rfl

theorem term_d (a : Reading m) (D : Fin n → Reading m) (x : RealSpace m) :
    extDeriv (term a D) x = volume (Fin.cons a D) := by
  ext v
  simp only [linear_d,term_apply,expand,mul_assoc]

end SharpPeriods.Hartshorne

end

/-!
## Sampling a ring on a possibly singular locus

Ring identities are only imposed on the locus.
Pullback to a smooth test germ turns them into
identities near the test point. The resulting
directional derivatives therefore satisfy the
algebraic derivation rules.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.DeRham SharpPeriods.Intrinsic Filter
open scoped Classical Topology

namespace SharpPeriods.Hartshorne

variable (K A : Type) [CommRing K] [CommRing A] [Algebra K A] {m q n : ℕ}
    (S : Set (RealSpace m)) (V : A → RealSpace m → ℂ)

def SmoothValue {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : RealSpace m → E) (x : RealSpace m) :=
  ∃ g, ContDiffAt ℝ 2 g x ∧ ∀ᶠ y in 𝓝 x, y ∈ S → g y = f y

structure Reads where
  point : ∀ x ∈ S, A →+* ℂ
  agrees : ∀ x hx a, point x hx a = V a x
  base : ∀ x ∈ S, ∀ y ∈ S, ∀ a, V (algebraMap K A a) x = V (algebraMap K A a) y
  smooth : ∀ x ∈ S, ∀ a, SmoothValue S (V a) x

variable {K A S V}

theorem SmoothValue.germ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Test S q)
    {u : RealSpace m → E} (hu : SmoothValue S u f.atPoint) : ContDiffAt ℝ 2 (u ∘ f.map) f.point := by
  obtain ⟨g,hg,he⟩ := hu
  refine (hg.comp f.point (f.smooth.of_le le_top)).congr_of_eventuallyEq ?_
  filter_upwards [f.smooth.continuousAt.eventually he,f.enters] with y hy hs
  exact (hy hs).symm

namespace Reads

variable (R : Reads K A S V) (f : Test S q) (v : Fin n → RealSpace q)

abbrev atTest (a : A) := V a ∘ f.map

include R in
theorem diff (a : A) : DifferentiableAt ℝ (atTest (V := V) f a) f.point :=
  (SmoothValue.germ f (R.smooth _ f.mem a)).differentiableAt (by simp)

def sample : Sample K A ℂ n where
  point := R.point f.atPoint f.mem
  tangent a i := fderiv ℝ (atTest (V := V) f a) f.point (v i)
  base a := by
    have he : atTest (V := V) f (algebraMap K A a) =ᶠ[𝓝 f.point] (fun _ => V (algebraMap K A a) f.atPoint) :=
      f.enters.mono fun y hy => R.base _ hy _ f.mem a
    funext i
    rw [he.fderiv_eq]
    simp
  add a b := by
    have he : atTest (V := V) f (a+b) =ᶠ[𝓝 f.point] (atTest (V := V) f a + atTest (V := V) f b) := by
      filter_upwards [f.enters] with y hy
      exact (R.agrees _ hy _).symm.trans ((map_add (R.point _ hy) a b).trans
        (congrArg₂ (· + ·) (R.agrees _ hy a) (R.agrees _ hy b)))
    funext i
    rw [he.fderiv_eq,fderiv_add (R.diff f a) (R.diff f b)]
    rfl
  mul a b := by
    have he : atTest (V := V) f (a*b) =ᶠ[𝓝 f.point] (atTest (V := V) f a * atTest (V := V) f b) := by
      filter_upwards [f.enters] with y hy
      exact (R.agrees _ hy _).symm.trans ((map_mul (R.point _ hy) a b).trans
        (congrArg₂ (· * ·) (R.agrees _ hy a) (R.agrees _ hy b)))
    funext i
    rw [he.fderiv_eq,fderiv_mul (R.diff f a) (R.diff f b),R.agrees,R.agrees]
    rfl

theorem point_apply (a : A) : (R.sample f v).point a = V a f.atPoint := R.agrees _ _ a

theorem along {I : Ideal A} (h : ∀ a ∈ I, ∀ x ∈ S, V a x = 0) : (R.sample f v).Along I :=
  fun a ha => (R.point_apply f v a).trans (h a ha _ f.mem)

variable {B : Type} [CommRing B] [Algebra K B] {l : ℕ}
    {T : Set (RealSpace l)} {W : B → RealSpace l → ℂ} (Q : Reads K B T W)
    (g : Test T q) (u : B →ₐ[K] A)

theorem natural (hp : g.point = f.point) (he : ∀ b, W b ∘ g.map =ᶠ[𝓝 f.point] V (u b) ∘ f.map) :
    Q.sample g v = (R.sample f v).comp u := by
  apply Sample.ext
  · intro b
    change (Q.sample g v).point b = (R.sample f v).point (u b)
    rw [point_apply,point_apply,Test.atPoint,Test.atPoint,hp]
    exact (he b).self_of_nhds
  · intro b i
    change fderiv ℝ (W b ∘ g.map) g.point (v i) = fderiv ℝ (V (u b) ∘ f.map) f.point (v i)
    rw [hp,(he b).fderiv_eq]

end Reads

end SharpPeriods.Hartshorne

end

/-!
## Recording a finite set of ring elements

The real and imaginary parts of the ring elements
appearing in the words and their coefficients
suffice as coordinates on a single form chart.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.DeRham SharpPeriods.Intrinsic Filter
open scoped Classical Topology

namespace SharpPeriods.Hartshorne

variable {K A X : Type} {a m n q : ℕ}

def part (i : Fin 2) : ℂ →L[ℝ] ℝ := if i = 0 then Complex.reCLM else Complex.imCLM

def places (T : Finset A) := Fintype.card (↥T × Fin 2)

def offsets (T : Finset A) : ↥T × Fin 2 ≃ Fin (places T) := Fintype.equivFin _

def grid (T : Finset A) (V : A → X → ℂ) (x : X) (i : Fin (places T)) :=
  let j := (offsets T).symm i
  part j.2 (V j.1.val x)

theorem grid_at (T : Finset A) (V : A → X → ℂ) (x : X) (j : ↥T × Fin 2) :
    grid T V x (offsets T j) = part j.2 (V j.1.val x) := by simp [grid]

def pick (T : Finset A) (b : A) : Reading (places T) :=
  if h : b ∈ T then Complex.ofRealCLM.comp (ContinuousLinearMap.proj (offsets T (⟨b,h⟩,0))) +
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj (offsets T (⟨b,h⟩,1))) else 0

theorem pick_at (T : Finset A) (V : A → X → ℂ) (x : X) {b : A} (hb : b ∈ T) :
    pick T b (grid T V x) = V b x := by
  rw [pick,dite_eq_left hb]
  change (grid T V x (offsets T (⟨b,hb⟩,0)) : ℂ) + Complex.I * grid T V x (offsets T (⟨b,hb⟩,1)) = _
  rw [grid_at,grid_at]
  apply Complex.ext <;> simp [part]

theorem grid_smooth {S : Set (RealSpace m)} {V : A → RealSpace m → ℂ} {x : RealSpace m} (T : Finset A)
    (h : ∀ i ∈ T, SmoothValue S (V i) x) : SmoothValue S (grid T V) x := by
  choose g hg he using fun i : ↥T => h i i.2
  let u := fun (y : RealSpace m) (i : Fin (places T)) =>
    let j := (offsets T).symm i
    part j.2 (g j.1 y)
  have hu : ContDiffAt ℝ 2 u x := contDiffAt_pi.mpr fun i =>
    (part ((offsets T).symm i).2).contDiff.contDiffAt.comp x (hg _)
  refine ⟨u,hu,?_⟩
  filter_upwards [eventually_all.mpr he] with y hy hs
  funext i
  exact congrArg (part _) (hy _ hs)

variable [CommRing A]

def elements (w : Raw A n) := w.support.biUnion (fun v => insert (w v) (Finset.univ.image v))

theorem coeff_mem {w : Raw A n} {v : Word A n} (h : v ∈ w.support) : w v ∈ elements w :=
  Finset.mem_biUnion.mpr ⟨v,h,Finset.mem_insert_self ..⟩

theorem word_mem {w : Raw A n} {v : Word A n} (h : v ∈ w.support) (i : Fin n) : v i ∈ elements w :=
  Finset.mem_biUnion.mpr ⟨v,h,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

theorem lead_mem {w : Raw A n} {v : Word A n} (h : v ∈ w.support) (i : Fin (n+1)) :
    (Fin.cons (w v) v : Word A (n+1)) i ∈ elements w := by
  cases i using Fin.cases with
  | zero => exact coeff_mem h
  | succ i => exact word_mem h i

end SharpPeriods.Hartshorne