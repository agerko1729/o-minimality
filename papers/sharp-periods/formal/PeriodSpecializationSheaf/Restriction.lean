module

public import PeriodMixedComparison.Strict
public import PeriodSpecializationAffine.Theorem

@[expose] public section

/-!
# Restrictions to affine principal opens
-/

namespace SharpPeriods.SpecializationSheaf

open Set Function CategoryTheory AlgebraicGeometry AlgebraicBundle AlgebraicBundleFree.Presented

set_option autoImplicit false

noncomputable section

/-!
## Vanishing of a regular section on a principal open
-/

section f3eval

open scoped AlgebraicGeometry Classical
variable {X : Schemes.Space} {M : X.left.Modules} {U V W : X.left.Opens}

def value (f : Γ(X.left,U)) (x : Schemes.Point X) (hx : Schemes.origin x ∈ U) :=
  Stalk.char x (Stalk.scalar _ hx f)

theorem basic_iff (f : Γ(X.left,U)) (x : Schemes.Point X) (hx : Schemes.origin x ∈ U) :
    Schemes.origin x ∈ X.left.basicOpen f ↔ value f x hx ≠ 0 := by
  have _ : IsLocalHom (Stalk.char x) := Scheme.isLocalHom_stalkClosedPointTo x.left
  exact (X.left.mem_basicOpen f _ hx).trans ((isUnit_map_iff (Stalk.char x) _).symm.trans isUnit_iff_ne_zero)

theorem evaluate {x : Schemes.Point X} (e : Dual M x) (hx : Schemes.origin x ∈ V)
    (k : V ≤ U) (f : Γ(X.left,U)) (l : ℕ) (v : Γ(M,V)) :
    e.eval (Stalk.cutRing k f ^ l • v) = value f x (k hx) ^ l * e.eval v := by
  rw [Dual.eq_germ _ _ hx,Dual.eq_germ _ _ hx,Stalk.germ_smul,map_smulₛₗ,map_pow,map_pow,Stalk.scalar_cut]
  rfl

theorem evaluate_self {x : Schemes.Point X} (e : Dual M x) (hx : Schemes.origin x ∈ U)
    (f : Γ(X.left,U)) (v : Γ(M,U)) : e.eval (f • v) = value f x hx * e.eval v := by
  rw [Dual.eq_germ _ _ hx,Dual.eq_germ _ _ hx,Stalk.germ_smul,map_smulₛₗ]
  rfl

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
theorem times (f : Γ(X.left,U)) {u v : Γ(M,U)}
    (h : Stalk.cut M (X.left.basicOpen_le f) u = Stalk.cut M (X.left.basicOpen_le f) v) :
    f • u = f • v := by
  refine RationalMorphism.separates _ _ fun x hx e => ?_
  rw [evaluate_self e hx,evaluate_self e hx]
  by_cases he : value f x hx = 0
  · rw [he,zero_mul,zero_mul]
  have hv := (basic_iff f x hx).mpr he
  rw [← e.restrict (X.left.basicOpen_le f) hv u,h,e.restrict _ hv v]

end f3eval

/-!
## Restrictions to affine principal opens
-/

section f3res

open scoped AlgebraicGeometry
variable {X : Schemes.Space} (M : X.left.Modules) {U V W : Op X} (k : V ≤ U)

def restrict : Op.sections U M →ₛₗ[(Op.res U V k).toRingHom] Op.sections V M :=
  {Stalk.cut M (show V.val ≤ U.val from k) with map_smul' := cut_smul M k}

theorem shorter (h : W ≤ V) (v : Op.sections U M) : restrict M h (restrict M k v) = restrict M (le_trans h k) v :=
  cut_cut M _ _ v

theorem on_basis (B : Frame.Basis M U.val) (i : Fin B.r) : restrict M k (B.frame le_rfl i) = B.frame k i :=
  B.res le_rfl _ i

theorem basic_res (f : Op.ring U) : (Op.basic V (Op.res U V k f)).val = V.val ⊓ (Op.basic U f).val :=
  X.left.basicOpen_res f (homOfLE (show V.val ≤ U.val from k)).op

variable (U) (f : Op.ring U)
def loc := Op.res U (Op.basic U f) (Op.basic_le U f)

theorem unit : IsUnit (loc U f f) := by
  let _ := (loc U f).toRingHom.toAlgebra
  let _ : IsLocalization.Away f (Op.ring (Op.basic U f)) := U.property.isLocalization_basicOpen f
  exact IsLocalization.Away.algebraMap_isUnit (S := Op.ring (Op.basic U f)) f

theorem clear_coeff (c : Op.ring (Op.basic U f)) : ∃ k r,loc U f f ^ k * c = loc U f r := by
  let _ := (loc U f).toRingHom.toAlgebra
  let _ : IsLocalization.Away f (Op.ring (Op.basic U f)) := U.property.isLocalization_basicOpen f
  obtain ⟨k,r,he⟩ := IsLocalization.Away.surj f c
  exact ⟨k,r,(mul_comm ..).trans he⟩

def take := restrict M (Op.basic_le U f)

theorem scalar (r : Op.ring U) (v : Op.sections U M) : take M U f (r • v) = loc U f r • take M U f v :=
  map_smulₛₗ _ _ _

def Clears (Q : Submodule (Op.ring U) (Op.sections U M)) (v : Op.sections (Op.basic U f) M) :=
  ∃ k w,w ∈ Q ∧ loc U f f ^ k • v = take M U f w

variable {M} (Q : Submodule (Op.ring U) (Op.sections U M)) {v w : Op.sections (Op.basic U f) M}

theorem clears_add (h : Clears M U f Q v) (h' : Clears M U f Q w) : Clears M U f Q (v+w) := by
  obtain ⟨k,a,ha,he⟩ := h
  obtain ⟨l,b,hb,hf⟩ := h'
  refine ⟨k+l,f^l • a + f^k • b,Q.add_mem (Q.smul_mem _ ha) (Q.smul_mem _ hb),?_⟩
  rw [map_add,scalar,scalar,map_pow,map_pow,← he,← hf,smul_add,← mul_smul,← mul_smul,
    pow_add,mul_comm (loc U f f ^ l)]

theorem clears_smul (c : Op.ring (Op.basic U f)) (h : Clears M U f Q v) : Clears M U f Q (c • v) := by
  obtain ⟨k,w,hw,he⟩ := h
  obtain ⟨l,r,hr⟩ := clear_coeff U f c
  refine ⟨l+k,r • w,Q.smul_mem r hw,?_⟩
  rw [scalar,← he,← hr,← mul_smul,← mul_smul,pow_add,mul_right_comm]

def extended := Submodule.span (Op.ring (Op.basic U f)) (take M U f '' (Q : Set (Op.sections U M)))

theorem clears (hv : v ∈ extended U f Q) : Clears M U f Q v := by
  change v ∈ Submodule.span _ _ at hv
  induction hv using Submodule.span_induction with
  | mem _ h => obtain ⟨w,hw,rfl⟩ := h;exact ⟨0,w,hw,by simp⟩
  | zero => exact ⟨0,0,Q.zero_mem,by rw [map_zero,smul_zero]⟩
  | add _ _ _ _ h k => exact clears_add _ _ _ h k
  | smul a _ _ h => exact clears_smul _ _ _ a h

theorem free (B : Frame.Basis M U.val) : Clears M U f ⊤ v := by
  apply clears
  have h := Op.basic_le U f
  have e : ⊤ ≤ extended U f (⊤ : Submodule _ (Op.sections U M)) := by
    rw [← (B.frame h).span_eq,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨B.frame le_rfl i,Submodule.mem_top,on_basis M h B i⟩
  exact e Submodule.mem_top

end f3res

end
end SharpPeriods.SpecializationSheaf
