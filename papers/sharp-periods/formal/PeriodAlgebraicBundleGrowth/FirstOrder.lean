module

public import PeriodAlgebraicBundleGrowth.Projection
public import Mathlib.RingTheory.FiniteType

@[expose] public section

/-! # The degree filtration on a module over a polynomial ring -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrowth.Polynomials

open Tower
variable {K R M : Type} [Field K] [CommRing R] [Algebra K R] [AddCommGroup M] [Module K M]
    [Module R M] [IsScalarTower K R M] {l r : ℕ} (t : Fin l → R) (e : Fin r → M)

abbrev Cube (l k : ℕ) := Fin l → Fin (k+1)

def power {k : ℕ} (v : Cube l k) : R := ∏ i, (t i)^(v i).val

def monomial (v : List (Fin l)) := (v.map t).prod

theorem monomial_power (v : List (Fin l)) : monomial t v = ∏ i, (t i)^(v.count i) := by
  induction v with
  | nil => simp [monomial]
  | cons i w ih =>
    have e (j) : (t j)^((i::w).count j) = (if i=j then t i else 1) * (t j)^(w.count j) := by
      by_cases h : i=j <;> simp [h,pow_succ']
    change t i * monomial t w = _
    simp only [e,Finset.prod_mul_distrib,← ih]
    simp

theorem represented {k : ℕ} (v : List (Fin l)) (hv : v.length ≤ k) : ∃ c : Cube l k, power t c = monomial t v := by
  let c : Cube l k := fun i => ⟨v.count i,Nat.lt_succ_of_le (List.count_le_length.trans hv)⟩
  exact ⟨c,(monomial_power t v).symm⟩

variable (K)

def vectors (k : ℕ) := {m : M | ∃ (v : List (Fin l)) (i : Fin r), v.length ≤ k ∧ monomial t v • e i = m}
def bounded (k : ℕ) := Submodule.span K (vectors t e k)
def cube (k : ℕ) (v : Cube l k × Fin r) := power t v.1 • e v.2

omit [Algebra K R] [IsScalarTower K R M] in
theorem mono : Monotone (bounded K t e) := by
  intro x y h
  refine Submodule.span_mono ?_
  rintro m ⟨v,i,hv,hh⟩
  exact ⟨v,i,hv.trans h,hh⟩

omit [Algebra K R] [IsScalarTower K R M] in
theorem contained (k : ℕ) : bounded K t e k ≤ Submodule.span K (range (cube t e k)) := by
  refine Submodule.span_mono ?_
  rintro m ⟨a,i,hm,rfl⟩
  obtain ⟨c,hc⟩ := represented t a hm
  exact ⟨(c,i),congrArg (· • e i) hc⟩

def tower : Tower K M where
  F := bounded K t e
  mono := mono K t e
  finite k := Module.Finite.iff_fg.mpr ((Submodule.fg_span (finite_range _)).of_le (contained K t e k))

omit [Algebra K R] [IsScalarTower K R M] in
theorem count (k : ℕ) : (tower K t e).size k ≤ r*(k+1)^l := by
  let f := cube t e k
  have _ := Module.Finite.iff_fg.mpr (Submodule.fg_span (R := K) (finite_range f))
  have h := Submodule.finrank_mono (contained K t e k)
  have hh := finrank_range_le_card (R := K) f
  have he : Fintype.card (Cube l k × Fin r) = r*(k+1)^l := by simp [Cube,mul_comm]
  exact (h.trans hh).trans_eq he

omit [Algebra K R] [IsScalarTower K R M] in
theorem head (i : Fin r) : e i ∈ bounded K t e 0 :=
  Submodule.subset_span ⟨[],i,le_rfl,one_smul R _⟩

def mult (a : R) : Module.End K M where
  toFun := (a • ·)
  map_add' := smul_add a
  map_smul' b v := smul_comm a b v

theorem step (i : Fin l) : (tower K t e).Steps 1 (mult K (t i)) := by
  intro k
  change bounded K t e k ≤ (bounded K t e (k+1)).comap (mult K (t i))
  refine Submodule.span_le.mpr ?_
  rintro m ⟨v,j,hv,rfl⟩
  exact Submodule.subset_span ⟨i::v,j,Nat.succ_le_succ hv,mul_smul _ _ _⟩

end SharpPeriods.AlgebraicBundleGrowth.Polynomials


end

/-! ## Finite generation over a polynomial normalization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrowth.Polynomials

open Tower
variable {K R M : Type} [Field K] [CommRing R] [Algebra K R] [AddCommGroup M] [Module K M]
    [Module R M] [IsScalarTower K R M] {l r : ℕ} (g : MvPolynomial (Fin l) K →ₐ[K] R) (e : Fin r → M)

def axes : Fin l → R := fun i => g (MvPolynomial.X i)

def Contains (t : Fin l → R) (S : Submodule K M) := ∀ i v, v ∈ S → t i • v ∈ S

theorem includes (S : Submodule K M) (hs : Contains (axes g) S) (p : MvPolynomial (Fin l) K)
    {v : M} (h : v ∈ S) : g p • v ∈ S := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq,g.commutes,IsScalarTower.algebraMap_smul]
    exact S.smul_mem c h
  | add a b ha hb =>
    rw [map_add,add_smul]
    exact S.add_mem ha hb
  | mul_X a i ha =>
    rw [map_mul,mul_comm,mul_smul]
    exact hs i _ ha

def Spans := ∀ v : M, ∃ a : Fin r → MvPolynomial (Fin l) K, ∑ i, g (a i) • e i = v

theorem exhausts (hs : Spans g e) : (tower K (axes g) e).Exhausts := by
  let V := tower K (axes g) e
  let S := ⨆ k, V.F k
  have he (v : M) : v ∈ S ↔ ∃ k, v ∈ V.F k := Submodule.mem_iSup_of_directed _ V.mono.directed_le
  have ha : Contains (axes g) S := by
    intro i v h
    obtain ⟨k,hk⟩ := (he _).mp h
    exact (he _).mpr ⟨k+1,step K (axes g) e i k _ hk⟩
  intro v
  apply (he _).mp
  obtain ⟨a,rfl⟩ := hs v
  exact S.sum_mem fun i _ => includes g S ha (a i) ((he _).mpr ⟨0,head K (axes g) e i⟩)

omit [Module K M] [IsScalarTower K R M] in
theorem generators [Module.Finite R M] (hg : g.toRingHom.Finite) : ∃ (r : ℕ) (e : Fin r → M), Spans g e := by
  let A := MvPolynomial (Fin l) K
  let _ : Algebra A R := g.toRingHom.toAlgebra
  let _ : Module A M := Module.compHom M g.toRingHom
  let _ : IsScalarTower A R M := ⟨fun a b m => by
    change (g a * b) • m = g a • b • m
    rw [mul_smul]⟩
  have _ : Module.Finite A R := hg
  have _ : Module.Finite A M := Module.Finite.trans R M
  obtain ⟨r,v,hv⟩ := Module.Finite.exists_fin (R := A) (M := M)
  exact ⟨r,v,fun m => (Submodule.mem_span_range_iff_exists_fun A).mp (hv.symm ▸ Submodule.mem_top)⟩

end SharpPeriods.AlgebraicBundleGrowth.Polynomials


end

/-! ## Linear growth of the degree under first-order operators -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrowth.Polynomials

open Tower
variable {K R M : Type} [Field K] [CommRing R] [Algebra K R] [AddCommGroup M] [Module K M]
    [Module R M] [IsScalarTower K R M] {l r : ℕ} (t : Fin l → R) (e : Fin r → M)

/-- Vanishing iterated commutator with two scalar multiplications. -/
def FirstOrder (R : Type) [CommRing R] [Algebra K R] [Module R M] [IsScalarTower K R M]
    (D : Module.End K M) := ∀ a b : R, Commute (bracket D (mult K a)) (mult K b)

variable {m : ℕ} (D : Module.End K M)

theorem steps (h₀ : ∀ i, D (e i) ∈ bounded K t e m)
    (hc : ∀ i, (tower K t e).Steps m (bracket D (mult K (t i)))) :
    (tower K t e).Steps m D := by
  let V := tower K t e
  have h (v : List (Fin l)) (i : Fin r) : D (monomial t v • e i) ∈ V.F (v.length + m) := by
    induction v with
    | nil => simpa [monomial,V,tower] using h₀ i
    | cons j v ih =>
      let w := monomial t v • e i
      let X := mult (M := M) K (t j)
      have hw : w ∈ V.F v.length := Submodule.subset_span ⟨v,i,le_rfl,rfl⟩
      have he : D (monomial t (j::v) • e i) = bracket D X w + X (D w) := by
        change D ((t j * monomial t v) • e i) = D (t j • w) - X (D w) + X (D w)
        rw [sub_add_cancel,mul_smul]
      rw [he,List.length_cons,Nat.succ_add]
      exact (V.F _).add_mem (V.mono (Nat.le_succ _) (hc j _ _ hw)) (step K t e j _ _ ih)
  intro k
  change bounded K t e k ≤ (V.F (k+m)).comap D
  refine Submodule.span_le.mpr ?_
  rintro z ⟨v,i,hv,rfl⟩
  exact V.mono (Nat.add_le_add_right hv m) (h v i)

theorem fixed (h₀ : ∀ i, D (e i) ∈ bounded K t e m) (hc : ∀ i, Commute D (mult K (t i))) :
    (tower K t e).Steps m D :=
  steps t e D h₀ fun i => by rw [bracket_zero (hc i)]; exact fun _ _ _ => Submodule.zero_mem _

theorem uniform {ι : Type} [Fintype ι] (T : ι → Module.End K M) (hv : (tower K t e).Exhausts)
    (ht : ∀ i, FirstOrder R (T i)) : ∃ d, ∀ i, (tower K t e).Steps d (T i) := by
  let f : (ι × Fin r) ⊕ (ι × Fin l × Fin r) → M :=
    Sum.elim (fun p => T p.1 (e p.2)) (fun p => bracket (T p.1) (mult K (t p.2.1)) (e p.2.2))
  choose k hk using fun p => hv (f p)
  let d := Finset.univ.sup k
  have h (p) : f p ∈ bounded K t e d := (tower K t e).mono (Finset.le_sup (Finset.mem_univ p)) (hk p)
  refine ⟨d,fun i => steps t e _ (fun j => h (.inl (i,j))) fun j => ?_⟩
  exact fixed t e _ (fun z => h (.inr (i,j,z))) (fun k => ht i _ _)

def scaled (V : Tower K M) (d : ℕ) : Tower K M where
  F k := V.F (k*(d+1))
  mono _ _ h := V.mono (Nat.mul_le_mul_right (d+1) h)
  finite _ := V.finite _

theorem growth {n : ℕ} (P : Weyl K n M) (he : (tower K t e).Exhausts)
    (hl : l ≤ n) (hT : ∀ i, FirstOrder R (P.action i)) : P.Holonomic := by
  obtain ⟨d,hd⟩ := uniform t e _ he hT
  let V := tower K t e
  refine ⟨scaled V d,r*(d+1)^n,?_,?_,?_⟩
  · intro v
    obtain ⟨k,hk⟩ := he v
    exact ⟨k,V.mono (Nat.le_mul_of_pos_right k (Nat.succ_pos d)) hk⟩
  · intro i k v h
    apply V.mono (show k*(d+1)+d ≤ (k+1)*(d+1) by rw [Nat.succ_mul]; omega)
    exact hd i _ v h
  intro k
  have h := count K t e (k*(d+1))
  have hw : k*(d+1)+1 ≤ (d+1)*(k+1) := by rw [Nat.mul_comm (d+1),Nat.succ_mul]; omega
  have hn := (Nat.pow_le_pow_right (Nat.succ_pos _) hl).trans (Nat.pow_le_pow_left hw n)
  rw [mul_pow] at hn
  rw [mul_assoc]
  exact h.trans (Nat.mul_le_mul_left r hn)

theorem of_finite [Module.Finite R M] {n : ℕ} (P : Weyl K n M)
    (g : MvPolynomial (Fin l) K →ₐ[K] R) (hf : g.toRingHom.Finite) (hl : l ≤ n)
    (hT : ∀ i, FirstOrder R (P.action i)) : P.Holonomic :=
  let ⟨_,v,hv⟩ := generators (M := M) g hf
  growth (axes g) v P (exhausts g v hv) hl hT

end SharpPeriods.AlgebraicBundleGrowth.Polynomials
