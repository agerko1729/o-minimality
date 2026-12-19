module

public import PeriodSmoothBase.System
public import PeriodCovariant.Uniqueness

@[expose] public section

/-! # Algebraic vector fields along the local coordinates -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant


open Concrete Schemes
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  {s : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood s W)

omit [Algebra.FiniteType ℂ K] in
theorem extends_eq (q : K) (σ δ : Derivation ℂ (Away q) (Away q))
    (h : ∀ c : K, σ (algebraMap K (Away q) c) = δ (algebraMap K (Away q) c)) : σ = δ := by
  ext x
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (Submonoid.powers q) x
  have hh : σ (x * algebraMap K (Away q) b) = δ (x * algebraMap K (Away q) b) := by rw [he,h]
  rw [σ.leibniz,δ.leibniz,h] at hh
  exact (IsLocalization.map_units (Away q) b).mul_left_cancel (add_left_cancel hh)

theorem extends_field (i : Fin N.n) :
    Localization.prolong K (Away N.q) (N.frame.τ i) = N.frame.den i • N.d i := by
  apply extends_eq
  intro c
  exact (Localization.related K (Away N.q) _ c).trans (N.frame.acts i c)

theorem velocity_axis (i : Fin N.n) (x : Concrete.base (Away N.q)) :
    velocity N.q N.patch x (N.frame.τ i) =
      algebraMapOf x (N.frame.den i) • Pi.single i (1 : ℂ) := by
  funext j
  dsimp only [velocity]
  rw [extends_field]
  change algebraMapOf x (N.frame.den i * N.d i (N.t j)) = _
  rw [map_mul,N.dual.dual]
  by_cases h : i = j
  · subst j
    simp
  · simp [h,Ne.symm h]

/-- Evaluation of a scaled coefficient in the localized ring. -/
def entry (i : Fin N.n) (c : K) : Away N.q := (↑(N.frame.unit i).unit⁻¹ : Away N.q) * localize N.q c

theorem den_entry (i : Fin N.n) (c : K) :
    N.frame.den i * entry N i c = localize N.q c := by
  rw [entry,← mul_assoc,(N.frame.unit i).mul_val_inv,one_mul]

theorem den_nonzero (i : Fin N.n) (x : Concrete.base (Away N.q)) :
    algebraMapOf x (N.frame.den i) ≠ 0 := (IsUnit.map (algebraMapOf x) (N.frame.unit i)).ne_zero


end SharpPeriods.Variation.Covariant


end

/-! ## The dual covariant derivative on a finitely generated module -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant

open Concrete Schemes
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  {s : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood s W)
variable {M : Type} [AddCommGroup M] [Module K M]
    (D : Derivation ℂ K K → M → M)

abbrev Dual (K M : Type) [CommRing K] [Algebra ℂ K] [AddCommGroup M] [Module K M] (s : Concrete.base K) :=
  M →ₛₗ[(algebraMapOf s).toRingHom] ℂ

abbrev Family (K M : Type) [CommRing K] [Algebra ℂ K] [AddCommGroup M] [Module K M] :=
  ∀ y, Dual K M y

/-- A flat dual section, expressed directly on classes and
derivations of the base. There is no choice of frame in this
condition. -/
def Solves (F : Family K M) :=
  ∀ x, N.Fits (fun y => F y x) (fun τ y => F y (D τ x))

structure Generating (K M : Type) [CommRing K] [AddCommGroup M] [Module K M] where
  r : ℕ
  z : Fin r → M
  coefficients : M → Fin r → K
  resolves : ∀ c, ∑ i, coefficients c i • z i = c

omit [Algebra ℂ K] [Algebra.FiniteType ℂ K] in
theorem generating [Module.Finite K M] : Nonempty (Generating K M) := by
  obtain ⟨r,z,hz⟩ := Module.Finite.exists_fin (R:=K) (M:=M)
  choose a ha using fun c : M => (Submodule.mem_span_range_iff_exists_fun K).mp
    (show c ∈ Submodule.span K (range z) by rw [hz]; exact Submodule.mem_top)
  exact ⟨⟨r,z,a,ha⟩⟩

variable (T : Generating K M)

def eval (x : Concrete.base K) (v : Dual K M x) (i : Fin T.r) := v (T.z i)

omit [Algebra.FiniteType ℂ K] in
theorem scalar (x : Concrete.base K) (F : Dual K M x) (z : M) :
    F z = ∑ i, algebraMapOf x (T.coefficients z i) * F (T.z i) := by
  conv_lhs => rw [← T.resolves z]
  simp only [map_sum,map_smulₛₗ,smul_eq_mul]
  rfl

omit [Algebra.FiniteType ℂ K] in
theorem faithful (x : Concrete.base K) : Injective (eval T x) := by
  intro F G h
  ext z
  rw [scalar T x F,scalar T x G]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (congrFun h i)

def matrices (i : Fin N.n) (a b : Fin T.r) :=
  entry N i (T.coefficients (D (N.frame.τ i) (T.z a)) b)

def matrix := N.patch.coefficients (matrices N D T)

theorem holomorphic (i : Fin N.n) : Horizontal.HolMat (matrix N D T i) N.patch.domain :=
  fun a b => N.patch.analytic (matrices N D T i a b)

theorem matrix_eq (i : Fin N.n) {x : Concrete.base (Away N.q)} (hx : x ∈ place N.patch)
    (a b : Fin T.r) :
    algebraMapOf x (N.frame.den i) * matrix N D T i (read N.patch x) a b =
      algebraMapOf (along (principal N.q) x) (T.coefficients (D (N.frame.τ i) (T.z a)) b) := by
  change _ * N.patch.val (matrices N D T i a b) _ = _
  rw [val_read N.patch hx,← map_mul,matrices,den_entry]
  have h : algebraMapOf (along (principal N.q) x) = (algebraMapOf x).comp (localize N.q) :=
    CoverMap.target_char x
  rw [h]
  rfl


end SharpPeriods.Variation.Covariant


end

/-! ## Analytic representation of a horizontal dual section on generators -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant

open Concrete Schemes
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  {s : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood s W)
variable {M : Type} [AddCommGroup M] [Module K M]
    (D : Derivation ℂ K K → M → M)

open Matrix
variable (T : Generating K M) (F : Family K M)

theorem representation (hF : Solves N D F) :
    ∃ Y, Horizontal.Section N.patch.domain (matrix N D T) Y ∧
      ∀ x : N.region, Y (N.index x).val = eval T x.val (F x.val) := by
  choose V hV hv using fun a => hF (T.z a)
  let Y := fun y a => V a y
  have hy (x : Concrete.base (Away N.q)) (hx : x ∈ place N.patch) :
      Y (read N.patch x) = eval T (along (principal N.q) x) (F (along (principal N.q) x)) :=
    funext (fun a => (hv a x hx).1)
  have he (i : Fin N.n) (x : Concrete.base (Away N.q)) (hx : x ∈ place N.patch) :
      Horizontal.dv i Y (read N.patch x) = matrix N D T i (read N.patch x) *ᵥ Y (read N.patch x) := by
    let y := along (principal N.q) x
    funext a
    apply mul_left_cancel₀ (den_nonzero N i x)
    have h := (hv a x hx).2 (N.frame.τ i)
    rw [velocity_axis,map_smul,smul_eq_mul] at h
    change algebraMapOf x (N.frame.den i) * Horizontal.dv i Y (read N.patch x) a =
      F y (D (N.frame.τ i) (T.z a)) at h
    rw [h,scalar T y,hy x hx]
    unfold Matrix.mulVec dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc,matrix_eq N D T i hx]
    rfl
  refine ⟨Y,⟨hV,fun i x hx => ?_⟩,?_⟩
  · obtain ⟨y,hy⟩ := (parameter N.patch).surjective ⟨x,hx⟩
    have hh : read N.patch y.val = x := congrArg Subtype.val hy
    rw [← hh]
    exact he i y.val y.property
  rintro ⟨_,x,hx,rfl⟩
  exact (congrArg (fun c : ↥N.patch.domain => Y c.val) (coordinates_eq N.q N.patch ⟨x,hx⟩)).trans (hy x hx)

/-- Finite generation suffices for uniqueness of an intrinsic
dual section with a prescribed value at any one point. -/
theorem unique [Module.Finite K M] {G : Family K M}
    (hF : Solves N D F) (hG : Solves N D G)
    {x : Concrete.base K} (hx : x ∈ N.region) (he : F x = G x) :
    ∀ y ∈ N.region, F y = G y := by
  obtain ⟨T⟩ := generating (K:=K) (M:=M)
  obtain ⟨P,hP,hp⟩ := representation N D T F hF
  obtain ⟨Q,hQ,hq⟩ := representation N D T G hG
  let a : N.region := ⟨x,hx⟩
  have h₀ := (hp a).trans ((congrArg (eval T x) he).trans (hq a).symm)
  have h := Equation.unique N.patch.isOpen N.patch.stable (holomorphic N D T) hP hQ (N.index a).property h₀
  intro y hy
  let b : N.region := ⟨y,hy⟩
  exact faithful T y ((hp b).symm.trans ((h (N.index b).property).trans (hq b)))


end SharpPeriods.Variation.Covariant
