module

public import PeriodSpecializationCenter.Ideal
public import PeriodAlgebraicBundleShear.Conic
public import PeriodAlgebraicBundleShear.Conjugate

@[expose] public section

/-! # Frobenius dependence for homogeneous functions on phase space -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.SpecializationCenter

open AlgebraicBundleGrowth MvPolynomial

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K n M}

/-- Any n+1 homogeneous functions on phase space satisfy one homogeneous
relation valid after Frobenius substitution over a finite integral model. -/
theorem Criterion.dependent (h : Criterion P) {w : Fin (n+1) → ℕ}
    {v : Fin (n+1) → MvPolynomial (Symbol n) K}
    (hv : ∀ i, IsWeightedHomogeneous weight (v i) (w i)) :
    ∃ (q : MvPolynomial (Fin (n+1)) K) (k : ℕ),
      q ≠ 0 ∧ IsWeightedHomogeneous w q k ∧ aeval v q ∈ ideal P :=
  AlgebraicBundleShear.Conic.eliminate (ideal P) ((criterion_iff P).mp h) hv

theorem Criterion.expression (h : Criterion P) {w : Fin (n+1) → ℕ}
    {v : Fin (n+1) → Expr K (Symbol n)}
    (hv : ∀ i, IsWeightedHomogeneous weight (v i).poly (w i)) :
    ∃ (s : Expr K (Fin (n+1))) (k : ℕ),
      s.poly ≠ 0 ∧ IsWeightedHomogeneous w s.poly k ∧ Vanishes P (s.subst v) := by
  obtain ⟨q,k,hq,hh,he⟩ := h.dependent hv
  obtain ⟨s,rfl⟩ := Expr.surjective q
  exact ⟨s,k,hq,hh,by rwa [← mem_ideal,Expr.poly_subst]⟩

variable {ι τ σ : Type}

theorem Expr.defined_subst (s : Expr K ι) {R : Subring K} (hs : s.defined R)
    {v : ι → Expr K τ} (hv : ∀ i, (v i).defined R) : (s.subst v).defined R := by
  induction s <;> simp_all [subst]

omit [Field K] in
theorem Expr.rename_subst (s : Expr K ι) (e : ι → τ) (v : τ → Expr K σ) :
    (s.rename e).subst v = s.subst (v ∘ e) := by
  unfold rename
  induction s <;> simp [subst, *]

theorem Criterion.change (h : Criterion P) {Q : Weyl K n M} (v : Symbol n → Expr K (Symbol n))
    (hv : ∀ i, IsWeightedHomogeneous weight (v i).poly (weight i))
    (he : ∀ s, Vanishes P (s.subst v) → Vanishes Q s) : Criterion Q := by
  intro e
  obtain ⟨s,k,hs,hk,ht⟩ := h.expression (v := v ∘ e) (fun i => hv (e i))
  exact ⟨s,k,hs,hk,he _ (by rwa [Expr.rename_subst])⟩


end SharpPeriods.SpecializationCenter


end

/-! ## Shears on commuting Weyl coordinates -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleShear

open AlgebraicBundleGrowth SpecializationCenter
open scoped IsMulCommutative

variable {K M ι : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
  (P : Weyl K n M) (e : ι → Symbol n)

def Commuting := ∀ i j, Commute (P.action (e i)) (P.action (e j))

def ring : Subalgebra K (Module.End K M) := Algebra.adjoin K (range (P.action ∘ e))

variable {P e}

theorem Commuting.ring (h : Commuting P e) : IsMulCommutative (ring P e) :=
  Algebra.isMulCommutative_adjoin K (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _; exact h i j)

def coord (P : Weyl K n M) (e : ι → Symbol n) (i : ι) : ring P e :=
  ⟨_,Algebra.subset_adjoin (mem_range_self i)⟩

def evaluate (h : Commuting P e) : MvPolynomial ι K →ₐ[K] Module.End K M :=
  let _ := h.ring
  (ring P e).val.comp (MvPolynomial.aeval (coord P e))

@[simp] theorem evaluate_X (h : Commuting P e) (i : ι) :
    evaluate h (MvPolynomial.X i) = P.action (e i) := by
  unfold evaluate
  simp [coord]

theorem evaluate_commute (h : Commuting P e) (s t : MvPolynomial ι K) :
    Commute (evaluate h s) (evaluate h t) := by
  unfold Commute SemiconjBy
  rw [← map_mul,← map_mul,mul_comm]

theorem value (h : Commuting P e) (s : Expr K ι) :
    (s.rename e).op P.action 1 = evaluate h s.poly := by
  rw [Expr.op_rename]
  induction s <;> simp [Expr.op, Expr.poly, Algebra.algebraMap_eq_smul_one, *]

/-- The potential depends only on mutually commuting coordinates. The
correction for each symbol is polynomial and respects momentum degree. -/
structure Shear (P : Weyl K n M) (e : ι → Symbol n) where
  comm : Commuting P e
  potential : MvPolynomial ι K
  correction : Symbol n → MvPolynomial ι K
  formula : ∀ i, Conjugate.bracket (P.action i) (evaluate comm potential) = evaluate comm (correction i)
  homogeneous : ∀ i, MvPolynomial.IsWeightedHomogeneous (weight ∘ e) (correction i) (weight i)

namespace Shear
variable (S : Shear P e)

def op (i : Symbol n) := P.action i + evaluate S.comm (S.correction i)

theorem bracket (i j : Symbol n) :
    Conjugate.bracket (S.op i) (S.op j) = Conjugate.bracket (P.action i) (P.action j) := by
  let x := P.action i
  let y := P.action j
  let U := evaluate S.comm S.potential
  let X := evaluate S.comm (S.correction i)
  let Y := evaluate S.comm (S.correction j)
  have hXY : X*Y-Y*X = 0 := sub_eq_zero.mpr (evaluate_commute S.comm _ _).eq
  obtain ⟨c,hc⟩ := SpecializationCenter.bracket P i j
  change x*y-y*x = c at hc
  have h : x*Y-Y*x+(X*y-y*X) = 0 := by
    have hx : X = x*U-U*x := (S.formula i).symm
    have hy : Y = y*U-U*y := (S.formula j).symm
    rw [hx,hy]
    calc
      _ = (x*y-y*x)*U-U*(x*y-y*x) := by noncomm_ring
      _ = 0 := by rw [hc,(Int.cast_commute c U).eq,sub_self]
  change (x+X)*(y+Y)-(y+Y)*(x+X) = x*y-y*x
  calc
    _ = (x*y-y*x)+(X*Y-Y*X)+(x*Y-Y*x+(X*y-y*X)) := by noncomm_ring
    _ = _ := by rw [hXY,h,add_zero,add_zero]

def weyl : Weyl K n M where
  x i := S.op (.inl i)
  d i := S.op (.inr i)
  xx i j := sub_eq_zero.mp ((S.bracket _ _).trans (sub_eq_zero.mpr (P.xx i j).eq))
  dd i j := sub_eq_zero.mp ((S.bracket _ _).trans (sub_eq_zero.mpr (P.dd i j).eq))
  dx i j := (S.bracket _ _).trans (P.dx i j)

theorem action (i : Symbol n) : S.weyl.action i = S.op i := by cases i <;> rfl

theorem fixed (i : ι) : S.weyl.action (e i) = P.action (e i) := by
  rw [action,op,← S.formula,← evaluate_X S.comm,Conjugate.bracket,
    (evaluate_commute S.comm _ _).eq,sub_self,add_zero]

end Shear

end SharpPeriods.AlgebraicBundleShear


end

/-! ## Integral models before and after a shear -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleShear

open AlgebraicBundleGrowth SpecializationCenter
namespace Shear
variable {K M ι : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    {P : Weyl K n M} {e : ι → Symbol n} (S : Shear P e)

def u := (Expr.surjective S.potential).choose
def g (i : Symbol n) := (Expr.surjective (S.correction i)).choose
def variable' (i : Symbol n) := (Expr.X i).add ((S.g i).rename e)
def coeffs := S.u.coeffs ∪ Finset.univ.biUnion (fun i => (S.g i).coeffs)

theorem u_poly : S.u.poly = S.potential := (Expr.surjective _).choose_spec
theorem g_poly (i : Symbol n) : (S.g i).poly = S.correction i := (Expr.surjective _).choose_spec

theorem variable_homogeneous (i : Symbol n) :
    MvPolynomial.IsWeightedHomogeneous weight (S.variable' i).poly (weight i) := by
  rw [variable',Expr.poly,Expr.poly_rename,g_poly,MvPolynomial.rename_eq_aeval]
  exact (MvPolynomial.isWeightedHomogeneous_X K weight i).add
    (Conic.homogeneous (fun j => MvPolynomial.isWeightedHomogeneous_X K weight (e j)) (S.homogeneous i))

theorem action_eq (i : Symbol n) :
    S.weyl.action i = P.action i + ((S.g i).rename e).op P.action 1 := by
  rw [action,op,value S.comm,g_poly]

variable {R : Subring K} {L : Submodule R M} (h : ∀ a ∈ S.coeffs, a ∈ R)
include h

theorem u_defined : (S.u.rename e).defined R :=
  (Expr.defined_rename _ _).mpr (fun a ha => h a (Finset.mem_union_left _ ha))

theorem g_defined (i : Symbol n) : ((S.g i).rename e).defined R :=
  (Expr.defined_rename _ _).mpr (fun a ha => h a (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩)))

theorem variable_defined (i : Symbol n) : (S.variable' i).defined R :=
  (Expr.defined_add _ _).mpr ⟨Expr.defined_X _,S.g_defined h i⟩

theorem stable (hL : Stable P R L) : Stable S.weyl R L := by
  intro i v hv
  rw [action_eq]
  exact L.add_mem (hL i v hv) (Expr.maps L hL _ (S.g_defined h i) 1 hv)

theorem stable_back (hL : Stable S.weyl R L) : Stable P R L := by
  intro i v hv
  have he : S.weyl.action ∘ e = P.action ∘ e := funext S.fixed
  have he' : P.action i = S.weyl.action i - ((S.g i).rename e).op S.weyl.action 1 := by
    rw [action_eq,Expr.op_rename,Expr.op_rename,he,add_sub_cancel_right]
  rw [he']
  exact L.sub_mem (hL i v hv) (Expr.maps L hL _ (S.g_defined h i) 1 hv)

omit h in
def model (J : Model P) (h : ∀ a ∈ S.coeffs, a ∈ J.R) : Model S.weyl where
  R := J.R
  generated := J.generated
  L := J.L
  stable := S.stable h J.stable
  finite := by
    obtain ⟨A,ha,hb⟩ := J.finite
    exact ⟨A,ha,fun B hs => hb B (S.stable_back h hs)⟩

end Shear

end SharpPeriods.AlgebraicBundleShear
