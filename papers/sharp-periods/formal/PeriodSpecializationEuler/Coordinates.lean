module

public import PeriodAlgebraicBundleShear.Potential
public import PeriodSpecializationDixmier.Theorem
public import PeriodSpecializationKummer.Theorem

@[expose] public section

/-!
# A scalar translate of one coordinate via a linear potential
-/

namespace SharpPeriods.SpecializationEuler

open Function AlgebraicBundleGrowth SpecializationCenter SpecializationDixmier

set_option autoImplicit false

noncomputable section

/-!
## Permutation of phase coordinates
-/

section uBase

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K n M)
  (e : Equiv.Perm (Fin n))

abbrev permute := P.base e.toEmbedding

abbrev symbols := e.sumCongr e

theorem action : (permute P e).action = P.action ∘ symbols e := by funext i; cases i <;> rfl

theorem weight' : weight ∘ symbols e = weight := by funext i; cases i <;> rfl

theorem stable (R : Subring K) (L : Submodule R M) : Stable (permute P e) R L ↔ Stable P R L := by
  unfold Stable
  rw [action]
  exact ⟨fun h i => by obtain ⟨j,rfl⟩ := (symbols e).surjective i; exact h j,fun h _ => h _⟩

def model (J : Model P) : Model (permute P e) where
  R := J.R
  generated := J.generated
  L := J.L
  stable := (stable _ _ _ _).mpr J.stable
  finite := by
    obtain ⟨c,hc,he⟩ := J.finite
    exact ⟨c,hc,fun _ h => he _ ((stable _ _ _ _).mp h)⟩

theorem permutation (h : Criterion P) : Criterion (permute P e) := by
  intro a
  obtain ⟨s,k,hs,he,hh⟩ := h (symbols e ∘ a)
  rw [← comp_assoc,weight'] at he
  refine ⟨s,k,hs,he,fun x => ?_⟩
  obtain ⟨J,hj⟩ := hh x
  refine ⟨model P e J,hj.mono fun p hp hpr => ?_⟩
  obtain ⟨w,hw,he⟩ := hp hpr
  exact ⟨w,hw,by rw [Expr.op_rename,action,comp_assoc,← Expr.op_rename,he]⟩

end uBase

/-!
## A scalar translate of one coordinate via a linear potential
-/

section uMove

open AlgebraicBundleShear

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K (n+1) M) (c : K)

def normal (n : ℕ) : Pattern (n+1) := fun _ => true

def potential : Shear P (normal n).chosen :=
  (normal n).shear P (MvPolynomial.C c * MvPolynomial.X 0)
    ((MvPolynomial.isWeightedHomogeneous_X K (normal n).mass 0).C_mul c)

abbrev translate := (potential P c).weyl

theorem criterion (h : Criterion P) : Criterion (translate P c) := (potential P c).criterion h

theorem coordinate (j : Fin (n+1)) :
    (translate P c).x j = if j=0 then difference (P.x j) c else P.x j := by
  change P.x j + evaluate ((normal n).comm P) (-(MvPolynomial.pderiv j (MvPolynomial.C c * MvPolynomial.X 0))) = _
  rw [MvPolynomial.pderiv_mul,MvPolynomial.pderiv_C,MvPolynomial.pderiv_X,zero_mul,zero_add]
  by_cases he : j=0
  · subst j
    rw [ite_eq_left rfl,Pi.single_eq_same,mul_one,map_neg,← MvPolynomial.algebraMap_eq,AlgHom.commutes]
    exact (sub_eq_add_neg _ _).symm
  · simp [he,Ne.symm he]

theorem derivative (j : Fin (n+1)) : (translate P c).d j = P.d j :=
  (potential P c).fixed j

def euler {k : ℕ} (W : Weyl K k M) (j : Fin k) := W.x j * W.d j

theorem translated (j : Fin n) : euler (translate P c) j.succ = euler P j.succ := by
  rw [euler,coordinate,ite_eq_right (Fin.succ_ne_zero _),derivative]; rfl

end uMove

end
end SharpPeriods.SpecializationEuler
