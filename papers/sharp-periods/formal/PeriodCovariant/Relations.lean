module

public import PeriodCovariant.Module

@[expose] public section

/-! # Evaluation of the relations among generators of an algebraic module -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant.Generating

open Concrete Schemes
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  {s : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood s W)
variable {M : Type} [AddCommGroup M] [Module K M]
    (D : Derivation ℂ K K → M → M)

variable (T : Generating K M)

def present := Fintype.linearCombination K T.z

abbrev relations := T.present.ker

omit [Algebra ℂ K] [Algebra.FiniteType ℂ K] in
theorem surjective : Surjective T.present := fun c => ⟨T.coefficients c,T.resolves c⟩

instance : Module.Finite K T.relations := by
  let _ := Algebra.FiniteType.isNoetherianRing ℂ K
  exact Module.Finite.of_fg (IsNoetherian.noetherian T.relations)

variable (x : Concrete.base K) (v : Horizontal.Vector T.r)

def pair : Dual K (Fin T.r → K) x where
  toFun c := ∑ i, algebraMapOf x (c i) * v i
  map_add' a b := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.mul_sum,mul_assoc]

def Valid := ∀ c : T.relations, T.pair x v c = 0

omit [Algebra.FiniteType ℂ K] in
theorem evaluate (F : Dual K M x) (c : Fin T.r → K) :
    T.pair x (eval T x F) c = F (T.present c) := by
  simp only [present,Fintype.linearCombination_apply,map_sum,map_smulₛₗ,smul_eq_mul]
  rfl

omit [Algebra.FiniteType ℂ K] in
theorem valid (F : Dual K M x) : T.Valid x (eval T x F) := by
  intro c
  rw [evaluate,show T.present c = 0 from c.property,map_zero]

def interpret (h : T.Valid x v) : Dual K M x :=
  (T.relations.liftQ (T.pair x v) (fun _ hy => h ⟨_,hy⟩)).comp
    (T.present.quotKerEquivOfSurjective T.surjective).symm.toLinearMap

omit [Algebra.FiniteType ℂ K] in
theorem interpret_sum (h : T.Valid x v) (c : Fin T.r → K) :
    T.interpret x v h (T.present c) = T.pair x v c := by
  unfold interpret
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

omit [Algebra.FiniteType ℂ K] in
theorem eval_interpret (h : T.Valid x v) : eval T x (T.interpret x v h) = v := by
  funext i
  have he := T.interpret_sum x v h (Pi.single i 1)
  change _ = ∑ j,algebraMapOf x ((Pi.single i 1 : Fin T.r → K) j) * v j at he
  simpa [present,Fintype.linearCombination_apply,pair,eval,Pi.single_apply,apply_ite] using he

def reading : Dual K M x →ₗ[ℂ] Horizontal.Vector T.r where
  toFun := eval T x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Algebra.FiniteType ℂ K] in
theorem criterion : T.Valid x v ↔ v ∈ (T.reading x).range :=
  ⟨fun h => ⟨T.interpret x v h,T.eval_interpret x v h⟩,fun ⟨F,hF⟩ => hF ▸ T.valid x F⟩


end SharpPeriods.Variation.Covariant.Generating


end

/-! ## Leibniz rule for the relations among a system of generators -/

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

structure Leibniz : Prop where
  add : ∀ τ a b, D τ (a+b) = D τ a + D τ b
  scale : ∀ τ (a : K) z, D τ (a • z) = τ a • z + a • D τ z

namespace Leibniz

variable {D} (h : Leibniz D) (τ : Derivation ℂ K K)

def linear : M →+ M where
  toFun := D τ
  map_add' := h.add τ
  map_zero' := by have := h.scale τ 0 0; simpa using this

end Leibniz

namespace Generating

variable (T : Generating K M)

def derivative (τ : Derivation ℂ K K) (c : Fin T.r → K) :=
  (fun i => τ (c i)) + ∑ i, c i • T.coefficients (D τ (T.z i))

omit [Algebra.FiniteType ℂ K] in
theorem present_derivative (h : Leibniz D) (τ : Derivation ℂ K K) (c : Fin T.r → K) :
    T.present (T.derivative D τ c) = D τ (T.present c) := by
  have hr (y : M) : T.present (T.coefficients y) = y := T.resolves y
  rw [derivative,map_add,map_sum]
  simp only [map_smul,hr]
  simp only [present,Fintype.linearCombination_apply]
  change _ = h.linear τ _
  rw [map_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (h.scale τ (c j) (T.z j)).symm

def induced (h : Leibniz D) (τ : Derivation ℂ K K) (c : T.relations) : T.relations :=
  ⟨T.derivative D τ c,(T.present_derivative D h τ c).trans
    ((congrArg (D τ) c.property).trans (map_zero (h.linear τ)))⟩

end Generating


end SharpPeriods.Variation.Covariant


end

/-! ## Converting analytic partial derivatives to algebraic derivations -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant.Generating

open Concrete Schemes
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  {s : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood s W)
variable {M : Type} [AddCommGroup M] [Module K M]
    (D : Derivation ℂ K K → M → M)

variable (T : Generating K M)

open Matrix
variable (i : Fin N.n) {x : Concrete.base (Away N.q)} (hx : x ∈ place N.patch)

def value (c : K) := N.patch.val (localize N.q c)

omit [Algebra.FiniteType ℂ K] in
include hx in
theorem value_spec (c : K) : value N c (read N.patch x) = algebraMapOf (along (principal N.q) x) c := by
  have he : algebraMapOf (along (principal N.q) x) = (algebraMapOf x).comp (localize N.q) :=
    CoverMap.target_char x
  rw [value,val_read _ hx,he]
  rfl

include hx in
theorem value_derivative (c : K) :
    algebraMapOf x (N.frame.den i) * Horizontal.direction i (value N c) (read N.patch x) =
      algebraMapOf (along (principal N.q) x) (N.frame.τ i c) := by
  have he := Concrete.regular N.patch N.dual hx (localize N.q c)
    (Localization.prolong K (Away N.q) (N.frame.τ i))
  change fderiv ℂ (value N c) (read N.patch x) (velocity N.q N.patch x (N.frame.τ i)) = _ at he
  rw [velocity_axis,map_smul,smul_eq_mul] at he
  refine he.trans ?_
  rw [← value_spec N hx,value,val_read _ hx]
  exact congrArg _ (Localization.related K (Away N.q) _ c)

include hx in
theorem scaled (v : Horizontal.Vector T.r) (a : Fin T.r) :
    algebraMapOf x (N.frame.den i) * (matrix N D T i (read N.patch x) *ᵥ v) a =
      T.pair (along (principal N.q) x) v (T.coefficients (D (N.frame.τ i) (T.z a))) := by
  unfold Matrix.mulVec dotProduct
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc,matrix_eq N D T i hx]

theorem direction_sum {m n : ℕ} {f : Fin m → SharpLN.LN.Space n → ℂ} {x : SharpLN.LN.Space n}
    (h : ∀ j, DifferentiableAt ℂ (f j) x) (i : Fin n) :
    Horizontal.direction i (fun y => ∑ j,f j y) x = ∑ j,Horizontal.direction i (f j) x := by
  unfold Horizontal.direction
  rw [fderiv_fun_sum (fun j _ => h j)]
  simp


end SharpPeriods.Variation.Covariant.Generating


end

/-! ## The differential equation on algebraic relations -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant.Generating

open Concrete Schemes
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  {s : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood s W)
variable {M : Type} [AddCommGroup M] [Module K M]
    (D : Derivation ℂ K K → M → M)

variable (T : Generating K M)

open Matrix
variable {Y : SharpLN.LN.Space N.n → Horizontal.Vector T.r}
    {i : Fin N.n} (hY : Horizontal.HolVec Y N.patch.domain)
    (h : Horizontal.Equation N.patch.domain i (matrix N D T i) Y)
    (c : Fin T.r → K)

def response (Y : SharpLN.LN.Space N.n → Horizontal.Vector T.r)
    (x : SharpLN.LN.Space N.n) := ∑ j, value N (c j) x * Y x j

omit [Algebra.FiniteType ℂ K] in
include hY in
theorem analytic_response : AnalyticOnNhd ℂ (T.response N c Y) N.patch.domain :=
  fun x hx => Finset.analyticAt_fun_sum _ (fun j _ =>
    (N.patch.analytic (localize N.q (c j)) x hx).mul (hY j x hx))

variable {x : Concrete.base (Away N.q)} (hx : x ∈ place N.patch)

omit [Algebra.FiniteType ℂ K] in
include hx in
theorem response_spec :
    T.response N c Y (read N.patch x) = T.pair (along (principal N.q) x) (Y (read N.patch x)) c :=
  Finset.sum_congr rfl (fun j _ => congrArg (· * Y (read N.patch x) j) (value_spec N hx (c j)))

include hY h hx in
theorem chain_rule :
    algebraMapOf x (N.frame.den i) * Horizontal.direction i (T.response N c Y) (read N.patch x) =
      T.pair (along (principal N.q) x) (Y (read N.patch x)) (T.derivative D (N.frame.τ i) c) := by
  let y := read N.patch x
  let u := along (principal N.q) x
  have hy : y ∈ N.patch.domain := N.patch.onto hx
  let F := T.pair u (Y y)
  have ha (j : Fin T.r) : DifferentiableAt ℂ (value N (c j)) y :=
    (N.patch.analytic _ _ hy).differentiableAt
  have hb (j : Fin T.r) : DifferentiableAt ℂ (fun y => Y y j) y := (hY j y hy).differentiableAt
  have hg (j : Fin T.r) :
      algebraMapOf x (N.frame.den i) * Horizontal.direction i (fun y => Y y j) y =
        F (T.coefficients (D (N.frame.τ i) (T.z j))) := by
    change _ * Horizontal.dv i Y y j = _
    rw [h y hy]
    exact scaled N D T i hx _ j
  change _ * Horizontal.direction i (T.response N c Y) y = F (T.derivative D (N.frame.τ i) c)
  unfold response derivative
  rw [direction_sum (fun j => (ha j).fun_mul (hb j)),Finset.mul_sum,map_add,map_sum]
  change _ = (∑ j,algebraMapOf u (N.frame.τ i (c j)) * Y y j) + ∑ j,F (c j • _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Horizontal.direction_mul (ha j) (hb j),map_smulₛₗ,smul_eq_mul,mul_add,← mul_assoc,
    value_derivative N i hx,mul_left_comm, value_spec N hx,hg]
  rfl


end SharpPeriods.Variation.Covariant.Generating


end

/-! ## The companion system on a finite set of relations -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant.Generating

open Concrete Schemes
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  {s : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood s W)
variable {M : Type} [AddCommGroup M] [Module K M]
    (D : Derivation ℂ K K → M → M)

variable (T : Generating K M)

open Matrix
variable (hd : Leibniz D) (R : Generating K T.relations)
    (Y : SharpLN.LN.Space N.n → Horizontal.Vector T.r)

def relationsValue (x : SharpLN.LN.Space N.n) (j : Fin R.r) :=
  T.response N (R.z j).val Y x

omit [Algebra.FiniteType ℂ K] in
theorem relations_value {x : Concrete.base (Away N.q)} (hx : x ∈ place N.patch) :
    T.relationsValue N R Y (read N.patch x) = eval R (along (principal N.q) x)
      ((T.pair (along (principal N.q) x) (Y (read N.patch x))).domRestrict T.relations) :=
  funext (fun j => T.response_spec N (R.z j).val hx)

omit [Algebra.FiniteType ℂ K] in
theorem criterion_value (x : ↥N.region) :
    T.Valid x.val (Y (N.index x).val) ↔ T.relationsValue N R Y (N.index x).val = 0 := by
  obtain ⟨_,y,hy,rfl⟩ := x
  have he : (N.index ⟨along (principal N.q) y,mem_image_of_mem _ hy⟩).val = read N.patch y :=
    congrArg Subtype.val (coordinates_eq N.q N.patch ⟨y,hy⟩)
  rw [he,T.relations_value N R Y hy]
  let F := (T.pair (along (principal N.q) y) (Y (read N.patch y))).domRestrict T.relations
  change (∀ c, F c = 0) ↔ eval R _ F = eval R (along (principal N.q) y) 0
  exact ⟨fun h => funext (fun i => h (R.z i)),fun h c => DFunLike.congr_fun (faithful R _ h) c⟩

theorem relation_equation (i : Fin N.n) (hY : Horizontal.HolVec Y N.patch.domain)
    (h : Horizontal.Equation N.patch.domain i (matrix N D T i) Y) :
    Horizontal.Equation N.patch.domain i (matrix N (T.induced D hd) R i) (T.relationsValue N R Y) := by
  intro y hy
  obtain ⟨⟨x,hx⟩,he⟩ := (parameter N.patch).surjective ⟨y,hy⟩
  have hh : read N.patch x = y := congrArg Subtype.val he
  subst y
  funext j
  apply mul_left_cancel₀ (den_nonzero N i x)
  change _ * Horizontal.direction i (T.response N (R.z j).val Y) (read N.patch x) = _
  rw [T.chain_rule N D hY h _ hx,scaled N (T.induced D hd) R i hx,T.relations_value N R Y hx,
    evaluate, show R.present (R.coefficients (T.induced D hd _ _)) = _ from R.resolves _]
  rfl


end SharpPeriods.Variation.Covariant.Generating
