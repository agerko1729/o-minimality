module

public import PeriodAlgebraicBundleShear.Phase

@[expose] public section

/-! # Frobenius on the commuting variables of a shear -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleShear

open AlgebraicBundleGrowth SpecializationCenter
namespace Residue

open Reduction
variable {K M ι : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
  {P : Weyl K n M} {R : Subring K} {L : Submodule R M} (h : Stable P R L) (p : ℕ)

def ordinary (s : Expr K (Symbol n)) (hs : s.defined R) :=
  hom L p (operator h 1 s hs)

theorem constant (a : R) (hs : (Expr.C (a : K) : Expr K (Symbol n)).defined R) :
    ordinary h p _ hs = algebraMap R _ a := by
  rw [ordinary,← (hom L p).commutes]
  congr 1
  exact Subtype.ext (by simp [operator,Expr.op,Algebra.algebraMap_eq_smul_one]; rfl)

theorem variable' (i : Symbol n) (hs : (Expr.X i : Expr K (Symbol n)).defined R) :
    ordinary h p _ hs = action h p i := by
  rw [ordinary,action]
  congr 1

variable {s t : Expr K (Symbol n)} (hs : s.defined R) (ht : t.defined R)

theorem add : ordinary h p (s.add t) ((Expr.defined_add s t).mpr ⟨hs,ht⟩) =
    ordinary h p s hs + ordinary h p t ht := (hom L p).map_add (operator h 1 s hs) (operator h 1 t ht)

theorem mul : ordinary h p (s.mul t) ((Expr.defined_mul s t).mpr ⟨hs,ht⟩) =
    ordinary h p s hs * ordinary h p t ht := (hom L p).map_mul (operator h 1 s hs) (operator h 1 t ht)

theorem central (i : Symbol n) : Commute (action h p i ^ p) (ordinary h p s hs) := by
  induction s with
  | X j => rw [variable']; exact (commute h p j i).symm
  | C c =>
    rw [constant h p ⟨c,(Expr.defined_C c).mp hs⟩ hs]
    exact (Algebra.commutes _ _).symm
  | add s t ha hb =>
    obtain ⟨u,v⟩ := (Expr.defined_add s t).mp hs
    rw [add h p u v]
    exact (ha u).add_right (hb v)
  | mul s t ha hb =>
    obtain ⟨u,v⟩ := (Expr.defined_mul s t).mp hs
    rw [mul h p u v]
    exact (ha u).mul_right (hb v)

variable {e : ι → Symbol n} (he : Commuting P e)
include he

theorem commutes (f g : Expr K ι) (hf : (f.rename e).defined R) (hg : (g.rename e).defined R) :
    Commute (ordinary h p _ hf) (ordinary h p _ hg) := by
  apply Commute.map _ (hom L p)
  apply Subtype.ext
  change (f.rename e).op P.action 1 * (g.rename e).op P.action 1 =
    (g.rename e).op P.action 1 * (f.rename e).op P.action 1
  rw [AlgebraicBundleShear.value he,AlgebraicBundleShear.value he]
  exact (evaluate_commute he _ _).eq

theorem frobenius (hp : p.Prime) (f : Expr K ι) (hf : (f.rename e).defined R) :
    ordinary h p _ hf ^ p = Reduction.value h p _ hf := by
  nontriviality Module.End R (Space L p)
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP (Module.End R (Space L p)) p := (CharP.charP_iff_prime_eq_zero hp).mpr (natCast L p)
  induction f with
  | X i =>
    change (Expr.X (e i) : Expr K (Symbol n)).defined R at hf
    change ordinary h p (.X (e i)) _ ^ p = Reduction.value h p (.X (e i)) _
    rw [variable',Reduction.variable']
  | C a =>
    change (Expr.C a : Expr K (Symbol n)).defined R at hf
    let b : R := ⟨a,(Expr.defined_C a).mp hf⟩
    change ordinary h p (.C (b:K)) hf ^ p = Reduction.value h p (.C (b:K)) hf
    rw [constant h p b,Reduction.constant h p b,map_pow]
  | add s t ha hb =>
    obtain ⟨u,v⟩ := (Expr.defined_add (s.rename e) (t.rename e)).mp hf
    change ordinary h p ((s.rename e).add (t.rename e)) _ ^ p = Reduction.value h p ((s.rename e).add (t.rename e)) _
    rw [add h p u v,Reduction.add h p u v,add_pow_char_of_commute p (commutes h p he s t u v),ha,hb]
  | mul s t ha hb =>
    obtain ⟨u,v⟩ := (Expr.defined_mul (s.rename e) (t.rename e)).mp hf
    change ordinary h p ((s.rename e).mul (t.rename e)) _ ^ p = Reduction.value h p ((s.rename e).mul (t.rename e)) _
    rw [mul h p u v,Reduction.mul h p u v,(commutes h p he s t u v).mul_pow,ha,hb]

end Residue

end SharpPeriods.AlgebraicBundleShear


end

/-! ## Invariance of the Frobenius criterion under polynomial shears -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleShear

open AlgebraicBundleGrowth SpecializationCenter
namespace Shear
open Reduction

variable {K M ι : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    {P : Weyl K n M} {e : ι → Symbol n} (S : Shear P e)
    {R : Subring K} {L : Submodule R M} (h : Stable P R L)
    (hs : ∀ a ∈ S.coeffs, a ∈ R) {p : ℕ} (hp : p.Prime)

include hp in
theorem power (i : Symbol n) :
    Reduction.action (S.stable hs h) p i ^ p = Reduction.value h p _ (S.variable_defined hs i) := by
  let U := operator h 1 _ (S.u_defined hs)
  let Y := operator h 1 _ (S.g_defined hs i)
  have ha : Reduction.coord (S.stable hs h) i = Reduction.coord h i + Y := Subtype.ext (S.action_eq i)
  have hb : Conjugate.bracket (Reduction.coord h i) U = Y := by
    apply Subtype.ext
    change Conjugate.bracket (P.action i) ((S.u.rename e).op P.action 1) = ((S.g i).rename e).op P.action 1
    rw [AlgebraicBundleShear.value S.comm,AlgebraicBundleShear.value S.comm,S.u_poly,S.g_poly,S.formula]
  have hb' : Conjugate.bracket (Reduction.action h p i) (hom L p U) = hom L p Y := by
    rw [← hb]
    simp [Conjugate.bracket,Reduction.action]
  unfold Reduction.action
  rw [ha,map_add]
  change (Reduction.action h p i + hom L p Y)^p = _
  rw [Conjugate.power hp (natCast L p) _ _ _ hb'
    (Residue.commutes h p S.comm _ _ (S.g_defined hs i) (S.u_defined hs))
    (Residue.central h p (S.u_defined hs) i)]
  change _ + Residue.ordinary h p _ (S.g_defined hs i)^p =
    Reduction.value h p ((Expr.X i).add ((S.g i).rename e)) _
  rw [Reduction.add h p (Expr.defined_X i) (S.g_defined hs i),Reduction.variable',
    Residue.frobenius h p S.comm hp]

include hp in
theorem substitute (s : Expr K (Symbol n)) (ht : s.defined R) :
    Reduction.value (S.stable hs h) p s ht =
      Reduction.value h p (s.subst S.variable') (s.defined_subst ht (S.variable_defined hs)) := by
  induction s with
  | C c => rfl
  | X i => rw [Reduction.variable']; exact S.power h hs hp i
  | add s t a b =>
    obtain ⟨u,v⟩ := (Expr.defined_add s t).mp ht
    rw [Reduction.add _ _ u v,a,b]
    exact (Reduction.add h p _ _).symm
  | mul s t a b =>
    obtain ⟨u,v⟩ := (Expr.defined_mul s t).mp ht
    rw [Reduction.mul _ _ u v,a,b]
    exact (Reduction.mul h p _ _).symm

theorem transfer (s : Expr K (Symbol n)) (ht : Vanishes P (s.subst S.variable')) :
    Vanishes S.weyl s := by
  intro v
  obtain ⟨J,hJ⟩ := ht v
  obtain ⟨Q,ha,hb,hc⟩ := collect P (s.coeffs ∪ S.coeffs) {v} {J}
  have h₁ : s.defined Q.R := fun a h => ha a (Finset.mem_union_left _ h)
  have h₂ : ∀ a ∈ S.coeffs, a ∈ Q.R := fun a h => ha a (Finset.mem_union_right _ h)
  let x : Q.L := ⟨v,hb _ (by simp)⟩
  refine ⟨S.model Q h₂,hJ.mono fun p h' hp => (Reduction.vanishes (S.stable h₂ Q.stable) p h₁ x).mp ?_⟩
  rw [S.substitute Q.stable h₂ hp]
  obtain ⟨w,hw,eq⟩ := h' hp
  exact (Reduction.vanishes Q.stable p _ x).mpr ⟨w,(hc _ (by simp)).2 hw,eq⟩

theorem criterion (hc : Criterion P) : Criterion S.weyl :=
  hc.change S.variable' S.variable_homogeneous S.transfer

end Shear

end SharpPeriods.AlgebraicBundleShear
