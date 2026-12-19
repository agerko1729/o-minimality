module

public import Mathlib.RingTheory.Unramified.Basic
public import PeriodSpread.Theorem

@[expose] public section

/-!
# Finiteness over the parameter field from the Jacobian criterion
-/

namespace SharpPeriods.Point

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Finite algebraic fields from vanishing derivations
-/

section Fields

open SharpPeriods.Lattice

variable (K L : Type) [Field K] [Field L] [Algebra K L]

def deriv (f : KaehlerDifferential K L →ₗ[L] L) : RingDerivative L where
  op := f.toAddMonoidHom.comp (KaehlerDifferential.D K L).toLinearMap.toAddMonoidHom
  product a b := by
    change f (KaehlerDifferential.D K L (a*b)) = f (KaehlerDifferential.D K L a) * b + a * f (KaehlerDifferential.D K L b)
    rw [Derivation.leibniz,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring

theorem unramified (h : ∀ E : RingDerivative L, (∀ a, E.op (algebraMap K L a) = 0) → ∀ b, E.op b = 0) :
    Algebra.FormallyUnramified K L := by
  refine ⟨subsingleton_of_forall_eq 0 (fun x => ?_)⟩
  by_contra hx
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero L hx
  apply hf
  have hc (a : K) : (deriv K L f).op (algebraMap K L a) = 0 := by
    change f (KaehlerDifferential.D K L (algebraMap K L a)) = 0
    rw [Derivation.map_algebraMap,map_zero]
  have hb : Submodule.span L (range (KaehlerDifferential.D K L)) ≤ f.ker :=
    Submodule.span_le.mpr (by rintro _ ⟨b,rfl⟩; exact h (deriv K L f) hc b)
  rw [KaehlerDifferential.span_range_derivation] at hb
  exact hb (Submodule.mem_top : x ∈ ⊤)

theorem generated (s : Finset L)
    (h : ∀ z : L, ∃ a b : Algebra.adjoin K (s : Set L), (b : L) ≠ 0 ∧ z*b = a) :
    Algebra.EssFiniteType K L := by
  refine ⟨s,⟨⟨fun y => y.property,fun z => ?_,?_⟩⟩⟩
  · obtain ⟨a,b,hb,he⟩ := h z
    exact ⟨(a,⟨b,isUnit_iff_ne_zero.mpr hb⟩),he⟩
  · intro x y he
    have : x = y := Subtype.ext he
    exact ⟨1,by rw [this]⟩

end Fields

/-!
## Finiteness over the parameter field from the Jacobian criterion
-/

section Model

open SharpLN.LN Boxes Descent AlgebraicChart Horizontal.Principal SharpPeriods.Lattice Matrix MvPolynomial
open scoped Classical

variable {n a : ℕ} (L : Type) [Field L] [Algebra (FunctionField n) L] (A : Affine n a)

/-- Relations and field generation by rational functions on an
implicit chart. No derivatives or finite extension are given. -/
structure Coordinates where
  pol : CPoly (n+a) →+* L
  constants : ∀ z, pol (C z) = algebraMap (FunctionField n) L (coefficients z)
  params : ∀ i : Fin n, pol (A.eqs (i.castAdd a)) = algebraMap (FunctionField n) L (Nil.pos i)
  equations : ∀ i : Fin a, pol (A.eqs (i.natAdd n)) = 0
  points : ∀ x ∈ A.part, Root pol x
  generates : ∀ z : L, ∃ f : Fraction (n+a), Represents pol f z ∧ pol f.den ≠ 0

namespace Coordinates

variable {A L} (T : Coordinates L A)

def jac := T.pol.mapMatrix (jacobian A)

theorem unit (hne : A.part.Nonempty) : IsUnit T.jac.det := by
  obtain ⟨x,hx⟩ := hne
  apply isUnit_iff_ne_zero.mpr
  intro he
  have hz : T.pol (jacobian A).det = 0 := (T.pol.map_det _).trans he
  have hp := T.points x hx _ hz
  rw [(eval x).map_det] at hp
  exact ((isUnit_iff_isUnit_det _).mp (A.nonsingular x hx.1)).ne_zero hp

include T in
theorem finite_type : Algebra.EssFiniteType (FunctionField n) L := by
  let s := Finset.univ.image fun i => T.pol (X i)
  let M := Algebra.adjoin (FunctionField n) (s : Set L)
  have hc (z) : T.pol (C z) ∈ M := by rw [T.constants]; exact M.algebraMap_mem _
  have hx (i) : T.pol (X i) ∈ M := Algebra.subset_adjoin (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hf (u) : T.pol u ∈ M := Arithmetic.eval_inside T.pol M.toSubring hc hx u
  apply generated _ _ s
  intro z
  obtain ⟨p,hp,hn⟩ := T.generates z
  exact ⟨⟨_,hf p.num⟩,⟨_,hf p.den⟩,hn,(mul_comm ..).trans hp.symm⟩

theorem kills (hj : IsUnit T.jac.det) (D : RingDerivative L) (hu : ∀ a, D.op (algebraMap (FunctionField n) L a) = 0)
    (z : L) : D.op z = 0 := by
  let v := fun i => D.op (T.pol (X i))
  have he := D.chain T.pol (fun c => by rw [T.constants,hu])
  have hv : T.jac *ᵥ v = 0 := by
    funext i
    change ∑ k, T.pol (pderiv k (A.eqs i)) * D.op (T.pol (X k)) = 0
    rw [← he]
    induction i using Fin.addCases with
    | left i => rw [T.params,hu]
    | right i => rw [T.equations,map_zero]
  have hh := congrArg (fun w => T.jac⁻¹ *ᵥ w) hv
  rw [mulVec_mulVec,nonsing_inv_mul _ hj,one_mulVec,mulVec_zero] at hh
  have hp (p : CPoly (n+a)) : D.op (T.pol p) = 0 := by
    rw [he]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun hh i)
  obtain ⟨f,hf,hn⟩ := T.generates z
  have h := hp f.num
  rw [show T.pol f.num = _ from hf,D.product,hp,zero_mul,zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left hn

include T in
theorem finite (hne : A.part.Nonempty) : Module.Finite (FunctionField n) L := by
  let : Algebra.EssFiniteType (FunctionField n) L := T.finite_type
  let : Algebra.FormallyUnramified (FunctionField n) L := unramified _ _ (T.kills (T.unit hne))
  exact Algebra.FormallyUnramified.finite_of_free _ _

end Coordinates

end Model

end
end SharpPeriods.Point
