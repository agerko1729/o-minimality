module

public import PeriodSpecializationInitial.Normal

@[expose] public section

/-!
# Frobenius powers preserve the integral degrees
-/

namespace SharpPeriods.SpecializationInitial

open Set Function AlgebraicBundleGrowth SpecializationGraded SpecializationPush SpecializationTails SpecializationCenter SpecializationOperators

set_option autoImplicit false

noncomputable section

/-!
## A single graded model contains all integral initial classes
-/

section vLattice

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (T : Filtration P 0)

variable (G : Model T.gr)

def lattice (j : ℤ) := (T.V j).restrictScalars G.R ⊓ G.L.comap ((T.mark j).restrictScalars G.R)

theorem monotone : Monotone (lattice T G) := by
  intro j k h v hv
  rcases h.eq_or_lt with rfl | h
  · exact hv
  have hw : v ∈ T.V k := T.mono h.le hv.1
  refine ⟨hw,?_⟩
  change T.mark k v ∈ G.L
  rw [(T.zero_iff hw).mpr (T.mono (show j ≤ k-1 by omega) hv.1)]
  exact G.L.zero_mem

theorem maps (s : Symbol (n+1)) (j : ℤ) {v : M} (hv : v ∈ lattice T G j) :
    P.action s v ∈ lattice T G (j + degree 0 s) := by
  refine ⟨T.action s j hv.1,?_⟩
  change T.mark (j + degree 0 s) (P.action s v) ∈ G.L
  rw [← T.act_mark s hv.1]
  exact G.stable s _ hv.2

theorem up (j : ℤ) {v : M} (hv : v ∈ lattice T G j) : (normal P G.R).X v ∈ lattice T G (j+1) := by
  rw [deriv,Submodule.neg_mem_iff]
  exact maps T G (.inr 0) j hv

theorem down (j : ℤ) {v : M} (hv : v ∈ lattice T G j) : (normal P G.R).D v ∈ lattice T G (j-1) :=
  maps T G (.inl 0) j hv

theorem base_stable (j : ℤ) : SpecializationOperators.Stable (base P G.R) (lattice T G j) := by
  rintro f (rfl | ⟨s,rfl⟩) v hv
  · have h := up T G _ (down T G _ hv)
    rwa [sub_add_cancel] at h
  · have h := maps T G (move s) j hv
    rw [move_zero,add_zero] at h
    change (P.action ∘ move) s v ∈ _ at h
    rwa [lift_action] at h

theorem shift_mem {v : M} (hv : v ∈ lattice T G 0) (k : ℤ) :
    (normal P G.R).shift k v ∈ lattice T G k := by
  let W := normal P G.R
  have ha (i : ℕ) : (W.X ^ i) v ∈ lattice T G i := by
    induction i with
    | zero => exact hv
    | succ i ih => rw [pow_succ',Nat.cast_succ]; exact up T G _ ih
  have hd (i : ℕ) : (W.D ^ i) v ∈ lattice T G (-↑i) := by
    induction i with
    | zero => exact hv
    | succ i ih => rw [pow_succ',show -((i+1:ℕ) : ℤ) = -(i:ℤ)-1 by omega]; exact down T G _ ih
  exact match k with
  | .ofNat i => ha i
  | .negSucc i => hd (i+1)

theorem contained (c : Finset M) (h : ∀ v ∈ c, v ∈ lattice T G 0) (j : ℤ) :
    integral P G.R c j ≤ lattice T G j := by
  have he : layer P G.R c ≤ lattice T G 0 := SpecializationOperators.hull_le _ _ (base_stable T G 0) h
  refine iSup₂_le fun k hk => ?_
  rintro _ ⟨v,hv,rfl⟩
  exact monotone T G hk (shift_mem T G (he hv) k)

open scoped Classical
theorem one_model (R : Subring K) (hr : Arithmetic.Generated R) (c : Finset M) (hc : ∀ v ∈ c,v ∈ T.V 0) :
    ∃ G : Model T.gr, ∀ j v, v ∈ integral P R c j → v ∈ T.V j ∧ T.mark j v ∈ G.L := by
  let G := SpecializationCenter.model T.gr R hr (c.image (T.mark 0))
  have h (v : M) (hv : v ∈ c) : v ∈ lattice T G 0 :=
    ⟨hc v hv,mem_hull _ _ _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩)⟩
  exact ⟨G,fun j v hv => contained T G c h j hv⟩

end vLattice

/-!
## Ordered expressions for weighted monomials
-/

section vWord

variable {K ι : Type} [Field K] (w : ι → ℤ)

inductive Word : Expr K ι → ℤ → Prop
  | C (c : K) : Word (.C c) 0
  | X (s : ι) : Word (.X s) (w s)
  | mul {u v : Expr K ι} {a b : ℤ} (h : Word u a) (g : Word v b) : Word (u.mul v) (a+b)

theorem powers (i : ι) (k : ℕ) : Word w ((Expr.X i : Expr K ι).pow k) (k • w i) := by
  induction k with
  | zero => rw [zero_nsmul]; exact .C 1
  | succ k ih => rw [succ_nsmul]; exact ih.mul (.X i)

theorem monomial (a : K) (d : ι →₀ ℕ) : ∃ t : Expr K ι,
    t.poly = MvPolynomial.monomial d a ∧ Word w t (Finsupp.weight w d) := by
  induction d using Finsupp.induction with
  | zero => exact ⟨.C a,rfl,by rw [map_zero]; exact .C a⟩
  | single_add i k d _ _ ih =>
    obtain ⟨s,hs,hv⟩ := ih
    rw [add_comm (Finsupp.single i k),MvPolynomial.monomial_add_single,map_add,Finsupp.weight_single]
    exact ⟨s.mul ((Expr.X i).pow k),by rw [Expr.poly,Expr.poly_pow,hs,Expr.poly],hv.mul (powers w i k)⟩

omit [Field K] in
theorem rename {τ : Type} (e : τ → ι) {s : Expr K τ} {a : ℤ} (h : Word (w ∘ e) s a) :
    Word w (s.rename e) a := by
  induction h with
  | C c => exact .C c
  | X i => exact .X (e i)
  | mul _ _ ha hb => exact ha.mul hb

end vWord

/-!
## Frobenius powers preserve the integral degrees
-/

section vEvaluate

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (T : Filtration P 0)

variable {s : Expr K (Symbol (n+1))} {a : ℤ} (h : Word (degree 0) s a)
include h

theorem bounded (R : Subring K) (c : Finset M) (hs : s.defined R) (p : ℕ) (j : ℤ) {v : M}
    (hv : v ∈ integral P R c j) : s.op P.action p v ∈ integral P R c (j + p*a) := by
  induction h generalizing j v with
  | C k =>
    rw [mul_zero,add_zero]
    exact (integral P R c j).smul_mem (⟨k^p,R.pow_mem ((Expr.defined_C k).mp hs) _⟩ : R) hv
  | X i =>
    change (P.action i^p) v ∈ _
    induction p with
    | zero => simpa using hv
    | succ p ih =>
      rw [pow_succ',Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact integral_action c i _ ih
  | @mul t u b d _ _ ha hb =>
    obtain ⟨ht,hu⟩ := (Expr.defined_mul _ _).mp hs
    rw [add_comm b d,mul_add,← add_assoc]
    exact ha ht _ (hb hu _ hv)

theorem evaluate (p : ℕ) (j : ℤ) {v : M} (hv : v ∈ T.V j) :
    s.op P.action p v ∈ T.V (j+p*a) ∧
    s.op T.gr.action p (T.mark j v) = T.mark (j+p*a) (s.op P.action p v) := by
  induction h generalizing j v with
  | C k =>
    rw [mul_zero,add_zero]
    exact ⟨(T.V j).smul_mem _ hv,((T.mark j).map_smul _ _).symm⟩
  | X i =>
    simp only [Expr.op]
    induction p with
    | zero => simp [hv]
    | succ p ih =>
      rw [pow_succ',pow_succ',Nat.cast_succ,add_mul,one_mul,← add_assoc,Module.End.mul_apply,
        Module.End.mul_apply,ih.2,T.act_mark i ih.1]
      exact ⟨T.action i _ ih.1,rfl⟩
  | @mul t u b d _ _ ha hb =>
    obtain ⟨hu,he⟩ := hb j hv
    rw [add_comm b d,mul_add,← add_assoc,Expr.op,Expr.op,Module.End.mul_apply,Module.End.mul_apply,he]
    exact ha _ hu

end vEvaluate

end
end SharpPeriods.SpecializationInitial
