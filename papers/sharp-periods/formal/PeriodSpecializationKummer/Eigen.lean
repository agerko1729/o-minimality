module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import PeriodSpecializationImage.Theorem
public import PeriodSplit.Rational

@[expose] public section

/-!
# All arithmetic witnesses in the cyclic module have bounded coefficient rings
-/

namespace SharpPeriods.SpecializationKummer

open Function AlgebraicBundleGrowth SpecializationCenter

set_option autoImplicit false

noncomputable section

/-!
## Shifted Euler eigenvectors on the affine line
-/

section uEigen

open SpecializationTails
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] (A : Pair K M) {b : K}
  {v : M} (h : A.E v = b • v)
include h

theorem shifted (j : ℤ) : A.E (A.shift j v) = (b+j) • A.shift j v := by
  rw [A.weight,h,map_smul,add_smul,Int.cast_smul_eq_zsmul]

theorem minus (j : ℕ) : A.X ((A.D^(j+1)) v) = (b-j) • (A.D^j) v := by
  have he := shifted A h (-(j:ℤ))
  rw [A.down,Int.cast_neg,Int.cast_natCast,← sub_eq_add_neg] at he
  rw [pow_succ']
  exact he

theorem plus (j : ℕ) : A.D ((A.X^(j+1)) v) = (b+(j+1:ℕ)) • (A.X^j) v := by
  have he := shifted A h (j:ℤ)
  rw [A.up,Int.cast_natCast] at he
  rw [pow_succ',Module.End.mul_apply,A.d_x,he,Nat.cast_succ,← add_assoc,add_smul (b+_),one_smul]

def product (b : K) (k : ℕ) := ∏ j ∈ Finset.range k, (b-j)

theorem cancel (k : ℕ) : (A.X^k) ((A.D^k) v) = product b k • v := by
  induction k with
  | zero => simp [product]
  | succ k ih =>
    rw [pow_succ,Module.End.mul_apply,minus A h,map_smul,ih,← mul_smul,mul_comm,
      show product b (k+1) = product b k * (b-k) from Finset.prod_range_succ _ _]

variable (hv : v ≠ 0) (hb : ∀ i : ℤ, b ≠ i)
include hv hb

theorem nonzero (j : ℤ) : A.shift j v ≠ 0 := by
  have hx (k : ℕ) : (A.X^k) v ≠ 0 := by
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      intro he
      have hg := plus A h k
      rw [he,map_zero] at hg
      have h' := (smul_eq_zero.mp hg.symm).resolve_right ih
      exact hb (-(↑(k+1):ℤ)) (by rw [Int.cast_neg,Int.cast_natCast]; exact eq_neg_of_add_eq_zero_left h')
  have hd (k : ℕ) : (A.D^k) v ≠ 0 := by
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      intro he
      have hg := minus A h k
      rw [he,map_zero] at hg
      exact hb (k:ℤ) (by rw [Int.cast_natCast]; exact sub_eq_zero.mp ((smul_eq_zero.mp hg.symm).resolve_right ih))
  cases j
  · exact hx _
  · exact hd _

theorem independent [CharZero K] : LinearIndependent K (fun j : ℤ => A.shift j v) :=
  A.E.eigenvectors_linearIndependent' (fun j : ℤ => b+j) (fun _ _ he => Int.cast_injective (add_left_cancel he))
    _ (fun j => ⟨Module.End.mem_eigenspace_iff.mpr (shifted A h j),nonzero A h hv hb j⟩)

end uEigen

/-!
## An integral span of shifted Euler vectors
-/

section uStable

open SpecializationTails
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] (P : Weyl K 1 M)

def pair : Pair K M where
  X := P.x 0
  D := P.d 0
  bracket v := by simpa using P.dx_apply 0 0 v

def family (v : M) (i : ℤ) := (pair P).shift i v

def span (R : Subring K) (v : M) := Submodule.span R (Set.range (family P v))

theorem contains (R : Subring K) (v : M) (i : ℤ) : family P v i ∈ span P R v :=
  Submodule.subset_span (Set.mem_range_self i)

variable {b : K} {v : M} (h : (pair P).E v = b • v) {R : Subring K} (hb : b ∈ R)
include h hb

theorem sides (i : ℤ) : P.x 0 (family P v i) ∈ span P R v ∧ P.d 0 (family P v i) ∈ span P R v := by
  let A := pair P
  let S := span P R v
  have hu (j : ℕ) : (A.X^j) v ∈ S := contains P R v j
  have hd (j : ℕ) : (A.D^j) v ∈ S := by rw [← A.down]; exact contains P R v _
  cases i with
  | ofNat k =>
    change A.X ((A.X^k) v) ∈ S ∧ A.D ((A.X^k) v) ∈ S
    refine ⟨by rw [← Module.End.mul_apply,← pow_succ']; exact hu _,?_⟩
    cases k with
    | zero => simpa using hd 1
    | succ k =>
      rw [plus A h]
      exact S.smul_mem ⟨_,R.add_mem hb (natCast_mem R _)⟩ (hu _)
  | negSucc k =>
    change A.X ((A.D^(k+1)) v) ∈ S ∧ A.D ((A.D^(k+1)) v) ∈ S
    refine ⟨?_,by rw [← Module.End.mul_apply,← pow_succ']; exact hd _⟩
    rw [minus A h]
    exact S.smul_mem ⟨_,R.sub_mem hb (natCast_mem R _)⟩ (hd _)

theorem stable : Stable P R (span P R v) := by
  intro i
  change span P R v ≤ (span P R v).comap ((P.action i).restrictScalars R)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  rcases i with i|i <;> rw [Fin.eq_zero i]
  · exact (sides P h hb j).1
  · exact (sides P h hb j).2

end uStable

/-!
## All arithmetic witnesses in the cyclic module have bounded coefficient rings
-/

section uCapture

open scoped Classical
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] (P : Weyl K 1 M) (v : M)

def cyclic := Submodule.span K (Set.range (family P v))

theorem spread {u : M} (h : u ∈ cyclic P v) :
    ∃ c : Finset K, ∀ R : Subring K, (∀ a ∈ c, a ∈ R) → u ∈ span P R v := by
  obtain ⟨d,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  refine ⟨d.support.image d,fun R h => ?_⟩
  exact (span P R v).sum_mem (fun i hi => (span P R v).smul_mem
    ⟨d i,h _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)⟩ (contains P R v i))

theorem inside (R : Subring K) : span P R v ≤ (cyclic P v).restrictScalars R :=
  Submodule.span_le.mpr fun _ h => Submodule.subset_span h

variable {v} {b : K} (h : (pair P).E v = b • v)
include h

theorem differential : P.Stable (cyclic P v) := by
  intro i x hx
  obtain ⟨_,he⟩ := spread P v hx
  exact inside P v ⊤ (stable P h (show b ∈ (⊤ : Subring K) from Subring.mem_top b) i _ (he ⊤ (by simp)))

theorem capture (J : Model P) (s : Finset K) :
    ∃ R : Subring K, Arithmetic.Generated R ∧ b ∈ R ∧ (∀ a ∈ s, a ∈ R) ∧
      ∀ u ∈ J.L, u ∈ cyclic P v → u ∈ span P R v := by
  let U := J.L ⊓ (cyclic P v).restrictScalars J.R
  have hu : Stable P J.R U := fun i x hx => ⟨J.stable i x hx.1,differential P h i x hx.2⟩
  let L := SpecializationOperators.submodel J U inf_le_left hu
  let t := L.finite.choose
  choose c hc using fun x : t => spread P v (L.finite.choose_spec.1 _ x.prop).2
  obtain ⟨R,hr,hs,ht⟩ := coefficients (insert b (s ∪ Finset.univ.biUnion c)) {L.R} (by simp [L.generated])
  have hb := hs b (Finset.mem_insert_self _ _)
  refine ⟨R,hr,hb,fun _ h' => hs _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ h')),?_⟩
  have hm (x : M) (hx : x ∈ t) : x ∈ span P R v :=
    hc ⟨x,hx⟩ R fun a ha => hs a (Finset.mem_insert_of_mem (Finset.mem_union_right s
      (Finset.mem_biUnion.mpr ⟨⟨x,hx⟩,Finset.mem_univ _,ha⟩)))
  exact fun _ h₁ h₂ => L.enlarge (ht _ (by simp)) (stable P h hb) hm ⟨h₁,h₂⟩

end uCapture

end
end SharpPeriods.SpecializationKummer
