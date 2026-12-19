module

public import PeriodSmoothProjective.Intersections
public import PeriodSmoothProjective.Scheme
public import PeriodProj.Standard

@[expose] public section

/-!
# The degree-zero parts of the original homogeneous localizations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj

open scoped BigOperators

open MvPolynomial

/-!
## The changed charts realize the degree-zero pieces of the original graded algebra
-/

section Homogeneous

open Proj Koszul Coherent

namespace Cover

variable {ι K R : Type} [LinearOrder ι] [Fintype ι] [Field K] [CommRing R] [Algebra K R]
  {p : ι → R} (C : Cover K p) (𝒜 : ℕ → Submodule K R) [GradedRing 𝒜]
  (h : Proj.Standard K p 𝒜)

include h in
omit [GradedRing 𝒜] in
theorem new_degree (t : C.Dim) : C.new t ∈ 𝒜 (C.d+1) := by
  rw [← h]
  exact ⟨C.formula t,C.degree t,rfl⟩

include h in
theorem product_degree (V : Finset C.Dim) : prodAt C.new V ∈ 𝒜 ((C.d+1)*V.card) := by
  induction V using Finset.induction_on with
  | empty => simp [prodAt]; exact SetLike.GradedOne.one_mem
  | insert t V ht ih =>
    rw [Finset.card_insert_of_notMem ht,mul_add,mul_one,add_comm]
    unfold prodAt
    rw [Finset.prod_insert ht]
    exact SetLike.GradedMul.mul_mem (C.new_degree 𝒜 h t) ih

variable (S : Face C.Dim) (a : C.Index) (i : ι) (hi : C.idx a i ∈ S.val)

include hi in
theorem axis_invertible : IsUnit (incl C.new S (p i)) := by
  have hm := (C.unit_axis a i).map (widen K C.new (C.le_cell a i hi))
  exact change_incl K C.new (C.le_cell a i hi) (p i) ▸ hm

theorem compare_scale {d : ℕ} {q : Poly ι K} (hq : q ∈ forms ι K d) :
    incl C.new S (aeval p q) =
      incl C.new S (p i)^d * (C.compare a i hi (value p i q)).val := by
  let f := (widen K C.new (C.le_cell a i hi)).comp (C.toAmbient a i)
  have he (u : R) : f (incl p (basic i) u) = incl C.new S u := by
    rw [show f _ = widen K C.new (C.le_cell a i hi) (C.toAmbient a i (incl p (basic i) u)) from rfl,
      C.toAmbient_incl,change_incl]
  have hh := congrArg f (scale_basic p i hq)
  rw [map_mul,map_pow,he,he] at hh
  exact hh

theorem compare_prod :
    incl C.new S (prodAt C.new S.val) = incl C.new S (p i)^((C.d+1)*S.val.card) *
      (C.compare a i hi (C.openFunction i S)).val := by
  let f := (chart K C.new S).val.comp (C.compare a i hi)
  change incl C.new S (∏ t ∈ S.val,C.new t) = _ * f (∏ t ∈ S.val,value p i (C.formula t))
  have he (t : C.Dim) : incl C.new S (C.new t) =
      incl C.new S (p i)^(C.d+1) * f (value p i (C.formula t)) := C.compare_scale S a i hi (C.degree t)
  simp only [map_prod,he,Finset.prod_mul_distrib,Finset.prod_const,pow_mul]

include h in
theorem fraction (k : ℕ) (v : R) (hv : v ∈ 𝒜 (k • ((C.d+1)*S.val.card))) :
    incl C.new S (prodAt C.new S.val)^k *
      (HomogeneousLocalization.Away.mk 𝒜 (C.product_degree 𝒜 h S.val) k v hv).val = incl C.new S v := by
  rw [HomogeneousLocalization.Away.val_mk,Localization.mk_eq_mk',← map_pow]
  exact IsLocalization.mk'_spec' (Loc C.new S) v (Away.power (prodAt C.new S.val) k)

include h in
theorem val_mem (x : Homogeneous K C.new 𝒜 S) : x.val ∈ chart K C.new S := by
  let t := Sheaves.pivot S
  have ht : C.idx (C.patch t) (C.axis t) ∈ S.val := by rw [C.idx_inv]; exact Sheaves.pivot_mem S
  let f := C.compare _ _ ht
  let w := f (C.openFunction (C.axis t) S)
  let z := incl C.new S (p (C.axis t))
  have hw : IsUnit w := (C.compares _ _ ht).unit
  have hz : IsUnit z := C.axis_invertible S _ _ ht
  obtain ⟨k,v,hv,rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 (C.product_degree 𝒜 h S.val) x
  let n := (C.d+1)*S.val.card
  have hh : v ∈ (forms ι K (↑(k*n):ℤ)).map (aeval p).toLinearMap := by rw [h]; exact hv
  obtain ⟨u,hu,rfl⟩ := hh
  let y := (HomogeneousLocalization.Away.mk 𝒜 (C.product_degree 𝒜 h S.val) k (aeval p u) hv).val
  let b := f (value p (C.axis t) u)
  have he : w.val ^ k * y = b.val := by
    apply (hz.pow (k*n)).mul_left_cancel
    have h₁ : incl C.new S (prodAt C.new S.val) = z^n*w.val := C.compare_prod S _ _ ht
    have h₂ : incl C.new S (aeval p u) = z^(k*n)*b.val := C.compare_scale S _ _ ht hu
    rw [← h₂,← mul_assoc,mul_comm k n,pow_mul,← mul_pow,← h₁]
    exact C.fraction 𝒜 h S k _ hv
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (hw.pow k)
  have hm : w.val^k * u.val = 1 := congrArg Subtype.val hu
  change y ∈ chart K C.new S
  rw [show y = (u*b).val from (by change y = u.val*b.val; rw [← he,← mul_assoc,mul_comm u.val,hm,one_mul])]
  exact (u*b).prop

end Cover

end Homogeneous

/-!
## Ring isomorphisms from homogeneous localizations and their canonical restrictions
-/

section Isomorphism

open Proj Koszul Coherent

namespace Cover

variable {ι K R : Type} [LinearOrder ι] [Fintype ι] [Field K] [CommRing R] [Algebra K R]
  {p : ι → R} (C : Cover K p) (𝒜 : ℕ → Submodule K R) [GradedRing 𝒜]
  (h : Proj.Standard K p 𝒜) (S : Face C.Dim)

def fromGraded : Homogeneous K C.new 𝒜 S →+* chart K C.new S where
  toFun x := ⟨x.val,C.val_mem 𝒜 h S x⟩
  map_one' := Subtype.ext HomogeneousLocalization.val_one
  map_zero' := Subtype.ext HomogeneousLocalization.val_zero
  map_add' _ _ := Subtype.ext (HomogeneousLocalization.val_add _ _)
  map_mul' _ _ := Subtype.ext (HomogeneousLocalization.val_mul _ _)

theorem onto_ratio (i j : C.Dim) (hj : j ∈ S.val) :
    ∃ x, C.fromGraded 𝒜 h S x = frac K C.new S i j hj := by
  let v := prodAt C.new (S.val.erase j) * C.new i
  have hv : v ∈ 𝒜 (1 • ((C.d+1)*S.val.card)) := by
    have he := SetLike.GradedMul.mul_mem (C.product_degree 𝒜 h (S.val.erase j)) (C.new_degree 𝒜 h i)
    rw [one_smul,← Finset.card_erase_add_one hj,mul_add,mul_one]
    exact he
  refine ⟨HomogeneousLocalization.Away.mk 𝒜 (C.product_degree 𝒜 h S.val) 1 v hv,Subtype.ext ?_⟩
  apply (IsLocalization.Away.algebraMap_pow_isUnit (prodAt C.new S.val) 1 (S := Loc C.new S)).mul_left_cancel
  change incl C.new S (prodAt C.new S.val)^1 *
    (HomogeneousLocalization.Away.mk 𝒜 (C.product_degree 𝒜 h S.val) 1 v hv).val =
      incl C.new S (prodAt C.new S.val)^1 * Proj.ratio C.new S i j hj
  rw [C.fraction 𝒜 h S 1 v hv,pow_one,congrArg (incl C.new S) (prod_face C.new hj),map_mul]
  have he := clear C.new S i j hj
  unfold coord at he
  rw [map_mul,← he]
  ring

theorem onto_graded : Function.Surjective (C.fromGraded 𝒜 h S) := by
  intro y
  refine Proj.induction K C.new S (P := fun y => ∃ x, C.fromGraded 𝒜 h S x = y) (C.onto_ratio 𝒜 h S) (fun x => ?_) ?_ ?_ y
  · exact ⟨HomogeneousLocalization.fromZeroRingHom 𝒜 _ (constants 𝒜 x),Subtype.ext (scalar_val 𝒜 _ x)⟩
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨x+y,map_add _ _ _⟩
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨x*y,map_mul _ _ _⟩

def equiv : Homogeneous K C.new 𝒜 S ≃+* chart K C.new S :=
  RingEquiv.ofBijective (C.fromGraded 𝒜 h S) ⟨by
    intro x y hy
    exact HomogeneousLocalization.val_injective _ (congrArg Subtype.val hy),C.onto_graded 𝒜 h S⟩

variable {S} {T : Face C.Dim}

def restriction (g : S ≤ T) : Homogeneous K C.new 𝒜 S →+* Homogeneous K C.new 𝒜 T :=
  HomogeneousLocalization.awayMap 𝒜 (C.product_degree 𝒜 h (T.val \ S.val))
    (show prodAt C.new T.val = prodAt C.new S.val * prodAt C.new (T.val \ S.val) from
      (Finset.prod_sdiff (show S.val ⊆ T.val from g)).symm.trans (mul_comm _ _))

theorem natural (g : S ≤ T) (x : Homogeneous K C.new 𝒜 S) :
    C.equiv 𝒜 h T (C.restriction 𝒜 h g x) = res K C.new g (C.equiv 𝒜 h S x) := by
  apply Subtype.ext
  change (C.restriction 𝒜 h g x).val = widen K C.new g x.val
  rw [restriction,HomogeneousLocalization.val_awayMap]
  rfl

end Cover

end Isomorphism

end SharpPeriods.SmoothProj
