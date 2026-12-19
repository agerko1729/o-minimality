module

public import PeriodSmoothProjective.Coframes
public import PeriodProj.Numerators
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree

@[expose] public section

/-!
# Covering smooth projective charts with homogeneous standard smooth opens
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj

open scoped BigOperators

open MvPolynomial

/-!
## Homogeneous representatives in a single projective chart
-/

section Basic

open Koszul Coherent Proj

variable {ι K R : Type} [LinearOrder ι] [Field K] [CommRing R] [Algebra K R] (p : ι → R)

omit [LinearOrder ι] in
theorem at_basic (i : ι) : i ∈ (basic i).val := Finset.mem_singleton_self _
omit [LinearOrder ι] in
theorem eq_basic {j i : ι} (h : j ∈ (basic i).val) : j = i := Finset.mem_singleton.mp h
theorem pivot_basic (i : ι) : Sheaves.pivot (basic i) = i := eq_basic (Sheaves.pivot_mem _)
omit [LinearOrder ι] in
theorem prod_basic (i : ι) : prodAt p (basic i).val = p i := Finset.prod_singleton ..

abbrev Ring (K : Type) [Field K] [Algebra K R] (p : ι → R) (i : ι) := ↥(chart K p (basic i))

def value (i : ι) : Poly ι K →ₐ[K] Ring K p i := (Proj.atlas K p).eval (basic i)

theorem value_X (i j : ι) : value (K := K) p i (X j) = frac K p (basic i) j i (at_basic i) := by
  rw [value,Proj.eval_X]
  simp only [affine,pivot_basic]

theorem value_self (i : ι) : value (K := K) p i (X i) = 1 := by rw [value_X,frac_self]

theorem scale_basic (i : ι) {d : ℕ} {r : Poly ι K} (h : r ∈ forms ι K d) :
    incl p (basic i) (aeval p r) = coord p (basic i) i ^ d * (value p i r).val := by
  have hh := Proj.scale K p (basic i) r d h
  rw [pivot_basic] at hh
  exact hh

theorem represent (i : ι) (x : Ring K p i) :
    ∃ d : ℕ, ∃ q ∈ forms ι K d, value p i q = x := by
  obtain ⟨n,q,hq,he⟩ := (degree_zero K p (basic i) x.val).mp x.prop
  have hn : n*(basic i).val.card = n := by simp [basic]
  rw [hn] at hq
  refine ⟨n,q,hq,Subtype.ext (((unit p (basic i) (at_basic i)).pow n).mul_left_cancel ?_)⟩
  rw [congrArg (incl p (basic i)) (prod_basic p i)] at he
  exact (scale_basic p i hq).symm.trans he.symm

theorem standard_origin [Fintype ι] (h : SmoothProj.Standard K p)
    {n : ℕ} {D : SharpPeriods.Lattice.Calculus K (Fin n)} (hD : Spread.Commuting D) :
    Proper.Origin ((family h).connection hD) := (SmoothProj.atlas h).full hD

end Basic

/-!
## Choosing a homogeneous cover by standard smooth patches
-/

section Cover

open Koszul Coherent Algebra

variable {ι K R : Type} [LinearOrder ι] [Field K] [CommRing R] [Algebra K R] (p : ι → R)

/-- The index also records which old chart supplied the localization. -/
structure Cover (K : Type) [Field K] [Algebra K R] (p : ι → R) where
  Index : Type
  finite : Fintype Index
  owner : Index → ι
  d : ℕ
  form : Index → Poly ι K
  homogeneous : ∀ b, form b ∈ forms ι K d
  divides : ∀ b, X (owner b) ∣ form b
  covers : ∀ i, Ideal.span {x : Ring K p i | ∃ b, owner b = i ∧ value p i (form b) = x} = ⊤
  standard : ∀ b, IsStandardSmooth K (Localization.Away (value p (owner b) (form b)))

attribute [instance] Cover.finite

theorem pad (i : ι) (x : Ring K p i) :
    ∃ n : ℕ, ∀ d > n, ∃ f ∈ forms ι K d, X i ∣ f ∧ value p i f = x := by
  obtain ⟨n,u,hu,he⟩ := represent p i x
  refine ⟨n,fun d hd => ⟨X i ^ (d-n) * u,?_,?_,?_⟩⟩
  · have hh := forms_mul (var_forms i (d-n)) hu
    rwa [← Nat.cast_add,Nat.sub_add_cancel hd.le] at hh
  · exact (dvd_pow_self _ (Nat.sub_pos_of_lt hd).ne').trans (dvd_mul_right _ _)
  · rw [map_mul,map_pow,value_self,one_pow,one_mul,he]

def Smooth (K : Type) [Field K] [Algebra K R] (p : ι → R) :=
  ∀ i, Algebra.Smooth K (Ring K p i)

theorem cover_exists [Fintype ι] (h : Smooth K p) : Nonempty (Cover K p) := by
  classical
  have he (i : ι) : ∃ s : Finset (Ring K p i), Ideal.span (s : Set (Ring K p i)) = ⊤ ∧
      ∀ a ∈ s, IsStandardSmooth K (Localization.Away a) := by
    have := h i
    obtain ⟨s,hs,hf⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth K (Ring K p i)
    obtain ⟨u,hu,hv⟩ := (Ideal.span_eq_top_iff_finite s).mp hs
    exact ⟨u,hv,fun a ha => hf a (hu ha)⟩
  choose s hs hf using he
  let J := Σ i, ↥(s i)
  choose n hn using fun b : J => pad p b.1 b.2.val
  let d := Finset.univ.sup n + 1
  have hd (b : J) : n b < d := Nat.lt_succ_of_le (Finset.le_sup (f := n) (Finset.mem_univ b))
  choose q hq hu hv using fun b : J => hn b d (hd b)
  refine ⟨⟨J,inferInstance,Sigma.fst,d,q,hq,hu,?_,?_⟩⟩
  · intro i
    apply top_unique
    rw [← hs i]
    exact Ideal.span_mono (fun x hx => ⟨⟨i,⟨x,hx⟩⟩,rfl,hv ⟨i,⟨x,hx⟩⟩⟩)
  · intro b
    rw [hv]
    exact hf b.1 _ b.2.prop

end Cover

/-!
## Homogeneous change of projective coordinates subordinate to the local smooth cover
-/

section Coordinates

open Koszul Proj Coherent

namespace Cover

variable {ι K R : Type} [LinearOrder ι] [Fintype ι] [Field K] [CommRing R] [Algebra K R]
  {p : ι → R} (C : Cover K p)

abbrev Dim := Fin (Fintype.card (C.Index × ι))

def labels : C.Index × ι ≃ C.Dim := Fintype.equivFin _

def idx (a : C.Index) (i : ι) : C.Dim := C.labels (a,i)

def patch (t : C.Dim) := (C.labels.symm t).1
def axis (t : C.Dim) := (C.labels.symm t).2

theorem patch_idx (a : C.Index) (i : ι) : C.patch (C.idx a i) = a := by simp [patch,idx]
theorem axis_idx (a : C.Index) (i : ι) : C.axis (C.idx a i) = i := by simp [axis,idx]
theorem idx_inv (t : C.Dim) : C.idx (C.patch t) (C.axis t) = t := C.labels.apply_symm_apply t

def formula (t : C.Dim) := C.form (C.patch t) * X (C.axis t)
def new (t : C.Dim) := aeval p (C.formula t)
def coeff (a : C.Index) := aeval p (C.form a)
def evalOn (i : ι) (a : C.Index) := value p i (C.form a)

theorem degree (t : C.Dim) : C.formula t ∈ forms ι K (↑(C.d+1):ℤ) := by
  have h := forms_mul (C.homogeneous (C.patch t)) (var_forms (C.axis t) 1)
  simpa only [formula,pow_one,Nat.cast_add,Nat.cast_one] using h

theorem new_idx (a : C.Index) (i : ι) : C.new (C.idx a i) = C.coeff a * p i := by
  simp only [new,formula,coeff,patch_idx,axis_idx,map_mul,aeval_X]

theorem value_idx (a : C.Index) (j i : ι) :
    value p i (C.formula (C.idx a j)) = C.evalOn i a * value p i (X j) := by
  simp only [formula,patch_idx,axis_idx,map_mul,evalOn]

/-- The new homogeneous coordinates have no common zero on *any*
old projective chart, even scheme-theoretically. -/
theorem basepoint_free (i : ι) : Ideal.span (Set.range (fun t => value p i (C.formula t))) = ⊤ := by
  refine top_unique ?_
  rw [← C.covers i]
  refine Ideal.span_mono ?_
  rintro _ ⟨b,_,rfl⟩
  exact ⟨C.idx b i,by simp only [value_idx,value_self,mul_one,evalOn]⟩

end Cover

end Coordinates

end SharpPeriods.SmoothProj
