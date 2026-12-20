module

public import PeriodSpecializationCenter.Input

@[expose] public section

/-!
# Evaluation preserves any integral model containing the coefficients
-/

namespace SharpPeriods.SpecializationCenter

open AlgebraicBundleGrowth Function

set_option autoImplicit false

noncomputable section

/-!
## Finite integral models containing prescribed vectors and coefficients
-/

section cHull

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K n M)
  (R : Subring K) (t : Finset M)

def hull := sInf {S : Submodule R M | Stable P R S ∧ ∀ v ∈ t, v ∈ S}

theorem hull_le {S : Submodule R M} (h : Stable P R S) (ht : ∀ v ∈ t, v ∈ S) :
    hull P R t ≤ S := sInf_le ⟨h,ht⟩

theorem stable_hull : Stable P R (hull P R t) :=
  fun i v h => Submodule.mem_sInf.mpr fun _ hS => hS.1 i v ((hull_le P R t hS.1 hS.2) h)

theorem mem_hull {v : M} (hv : v ∈ t) : v ∈ hull P R t :=
  Submodule.mem_sInf.mpr fun _ h => h.2 v hv

def model (hg : Arithmetic.Generated R) (t : Finset M) : Model P where
  R := R
  generated := hg
  L := hull P R t
  stable := stable_hull P R t
  finite := ⟨t,fun _ h => mem_hull P R t h,fun _ h ht => hull_le P R t h ht⟩

variable {P R} (J : Model P)

theorem Model.induct {H : M → Prop} {t : Finset M}
    (ht : ∀ S : Submodule J.R M, Stable P J.R S → (∀ v ∈ t, v ∈ S) → J.L ≤ S)
    (h₀ : H 0) (ha : ∀ v w, H v → H w → H (v+w)) (hs : ∀ (a : K), a ∈ J.R → ∀ v, H v → H (a • v))
    (hd : ∀ i v, H v → H (P.action i v)) (hm : ∀ v ∈ t, H v) {v : M} (hv : v ∈ J.L) : H v :=
  ht {carrier := {v | H v}, zero_mem' := h₀, add_mem' := ha _ _,
      smul_mem' := fun a _ h => hs a a.prop _ h} hd hm hv

theorem Model.smul {a : K} (ha : a ∈ J.R) {v : M} (hv : v ∈ J.L) : a • v ∈ J.L :=
  J.L.smul_mem ⟨a,ha⟩ hv

theorem Model.enlarge {S : Submodule R M} (hr : J.R ≤ R) (hs : Stable P R S)
    (ht : ∀ v ∈ J.finite.choose, v ∈ S) : (J.L : Set M) ⊆ S := by
  intro v hv
  exact J.induct J.finite.choose_spec.2 S.zero_mem (fun _ _ => S.add_mem)
    (fun a ha _ => S.smul_mem ⟨a,hr ha⟩) hs ht hv

end cHull

/-!
## One integral model for finitely many witnesses
-/

section cCollect

open scoped Classical

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K n M)

theorem coefficients (s : Finset K) (A : Finset (Subring K)) (h : ∀ R ∈ A, Arithmetic.Generated R) :
    ∃ R : Subring K, Arithmetic.Generated R ∧ (∀ a ∈ s, a ∈ R) ∧ ∀ T ∈ A, T ≤ R := by
  let w := s ∪ Finset.univ.biUnion (fun i : A => (h i i.prop).choose)
  refine ⟨Subring.closure (w : Set K),⟨w,rfl⟩,fun _ h => Subring.subset_closure
    (Finset.mem_union_left _ h),fun T ht => ?_⟩
  let i : A := ⟨T,ht⟩
  rw [← (h T ht).choose_spec]
  apply Subring.closure_le.mpr
  exact fun a ha => Subring.subset_closure (Finset.mem_union_right s
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩))

def Contains (J L : Model P) : Prop := L.R ≤ J.R ∧ (L.L : Set M) ⊆ J.L

theorem collect (s : Finset K) (v : Finset M) (T : Finset (Model P)) :
    ∃ J : Model P, (∀ a ∈ s, a ∈ J.R) ∧ (∀ x ∈ v, x ∈ J.L) ∧ ∀ L ∈ T, Contains P J L := by
  obtain ⟨R,hr,hs,he⟩ := coefficients s (T.image Model.R) (by
    rintro _ h
    obtain ⟨J,_,rfl⟩ := Finset.mem_image.mp h
    exact J.generated)
  let w := v ∪ T.biUnion (fun J => J.finite.choose)
  let J := model P R hr w
  refine ⟨J,hs,fun x hx => mem_hull P R w (Finset.mem_union_left _ hx),fun L hl => ?_⟩
  have h := he L.R (Finset.mem_image.mpr ⟨L,hl,rfl⟩)
  exact ⟨h,L.enlarge h J.stable (fun x hx => mem_hull P R w
    (Finset.mem_union_right v (Finset.mem_biUnion.mpr ⟨L,hl,hx⟩)))⟩

variable {ι : Type}

def Expr.coeffs : Expr K ι → Finset K
  | C a => {a}
  | X _ => ∅
  | add a b => a.coeffs ∪ b.coeffs
  | mul a b => a.coeffs ∪ b.coeffs

def Expr.defined (s : Expr K ι) (R : Subring K) := ∀ a ∈ s.coeffs, a ∈ R

theorem Expr.defined_mono {s : Expr K ι} {R S : Subring K} (h : s.defined R) (he : R ≤ S) :
    s.defined S := fun _ ha => he (h _ ha)

end cCollect

/-!
## Evaluation preserves any integral model containing the coefficients
-/

section cBound

variable {K ι M : Type} [Field K] {R : Subring K}

namespace Expr

@[simp] theorem defined_C (c : K) : (C c : Expr K ι).defined R ↔ c ∈ R := by
  simp [defined,coeffs]

@[simp] theorem defined_X (i : ι) : (X i : Expr K ι).defined R := by simp [defined,coeffs]

@[simp] theorem defined_add (s t : Expr K ι) :
    (add s t).defined R ↔ s.defined R ∧ t.defined R := by
  simp only [defined,coeffs,Finset.mem_union,or_imp,forall_and]

@[simp] theorem defined_mul (s t : Expr K ι) :
    (mul s t).defined R ↔ s.defined R ∧ t.defined R := defined_add s t

variable [AddCommGroup M] [Module K M] {d : ι → Module.End K M} (S : Submodule R M)
  (hd : ∀ i v, v ∈ S → d i v ∈ S)
include hd

theorem maps (s : Expr K ι) (hs : s.defined R) (p : ℕ) : Set.MapsTo (s.op d p) S S := by
  induction s with
  | C c =>
    intro v hv
    exact S.smul_mem (⟨c^p,R.pow_mem ((defined_C c).mp hs) _⟩ : R) hv
  | X i =>
    intro v hv
    change (d i^p) v ∈ S
    induction p with
    | zero => exact hv
    | succ p ih => rw [pow_succ']; exact hd i _ ih
  | add s t hs' ht' =>
    obtain ⟨ha,hb⟩ := (defined_add s t).mp hs
    exact fun _ h => S.add_mem (hs' ha h) (ht' hb h)
  | mul s t hs' ht' =>
    obtain ⟨ha,hb⟩ := (defined_mul s t).mp hs
    exact fun _ h => hs' ha (ht' hb h)

end Expr

variable [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K n M} (J : Model P)

theorem Model.op {s : Expr K (Symbol n)} (hs : s.defined J.R) (p : ℕ) {v : M} (hv : v ∈ J.L) :
    s.op P.action p v ∈ J.L := Expr.maps J.L J.stable s hs p hv

end cBound

end
end SharpPeriods.SpecializationCenter
