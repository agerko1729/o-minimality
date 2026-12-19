module

public import PeriodSmoothProjective.Cover

@[expose] public section

/-!
# Comparing principal localizations before and after the change of coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj

open scoped BigOperators

open MvPolynomial

/-!
## Old coordinates in a chart of the new homogeneous embedding
-/

section Pull

open Proj

namespace Cover

variable {ι K R : Type} [LinearOrder ι] [Fintype ι] [Field K] [CommRing R] [Algebra K R]
  {p : ι → R} (C : Cover K p) (a : C.Index) (i : ι)

abbrev cell := basic (C.idx a i)
abbrev ambient := Loc C.new (C.cell a i)
abbrev target := Ring K C.new (C.idx a i)
abbrev insertCoord := incl C.new (C.cell a i)

theorem unit_product : IsUnit (C.insertCoord a i (C.coeff a) * C.insertCoord a i (p i)) := by
  rw [← map_mul,← new_idx]
  exact unit C.new _ (at_basic _)

theorem unit_axis : IsUnit (C.insertCoord a i (p i)) := isUnit_of_mul_isUnit_right (C.unit_product a i)
theorem unit_coeff : IsUnit (C.insertCoord a i (C.coeff a)) := isUnit_of_mul_isUnit_left (C.unit_product a i)

theorem unit_old : IsUnit (C.insertCoord a i (Koszul.prodAt p (basic i).val)) := by
  rw [congrArg (C.insertCoord a i) (prod_basic p i)]; exact C.unit_axis a i

def toAmbient : Loc p (basic i) →ₐ[K] C.ambient a i :=
  IsLocalization.Away.liftAlgHom _ (f := IsScalarTower.toAlgHom K R _) (C.unit_old a i)

theorem toAmbient_incl (x : R) :
    C.toAmbient a i (incl p (basic i) x) = C.insertCoord a i x :=
  IsLocalization.Away.lift_eq _ (C.unit_old a i) x

def ratio (b : C.Index) (j : ι) : C.target a i :=
  frac K C.new _ (C.idx b j) (C.idx a i) (at_basic _)

theorem ratio_clear (b : C.Index) (j : ι) :
    (C.ratio a i b j).val * (C.insertCoord a i (C.coeff a) * C.insertCoord a i (p i)) =
      C.insertCoord a i (C.coeff b) * C.insertCoord a i (p j) := by
  rw [← map_mul,← map_mul,← new_idx,← new_idx]
  exact clear C.new (C.cell a i) _ _ (at_basic (C.idx a i))

theorem toAmbient_ratio (j : ι) :
    C.toAmbient a i (Proj.ratio p (basic i) j i (at_basic i)) = (C.ratio a i a j).val := by
  apply (C.unit_product a i).mul_right_cancel
  rw [C.ratio_clear,mul_left_comm,← toAmbient_incl C a i (p i),← map_mul,Proj.clear,toAmbient_incl]

def pull : Ring K p i →ₐ[K] C.target a i :=
  ((C.toAmbient a i).comp (chart K p _).val).codRestrict _ (by
    intro x
    have h : chart K p (basic i) ≤ (chart K C.new (C.cell a i)).comap (C.toAmbient a i) := by
      apply Algebra.adjoin_le
      rintro _ ⟨j,k,hk,rfl⟩
      have he : k = i := eq_basic hk
      subst k
      change C.toAmbient a i (Proj.ratio p (basic i) j i hk) ∈ chart K C.new (C.cell a i)
      rw [toAmbient_ratio]
      exact (C.ratio a i a j).prop
    exact h x.prop)

theorem pull_X (j : ι) : C.pull a i (value p i (X j)) = C.ratio a i a j := by
  rw [value_X]
  exact Subtype.ext (C.toAmbient_ratio a i j)

theorem pull_scale (b : C.Index) :
    C.insertCoord a i (p i)^C.d * (C.pull a i (C.evalOn i b)).val = C.insertCoord a i (C.coeff b) := by
  have h := congrArg (C.toAmbient a i) (scale_basic p i (C.homogeneous b))
  rw [map_mul,map_pow,toAmbient_incl,toAmbient_incl] at h
  exact h.symm

end Cover

end Pull

/-!
## The new basic chart as a localization of the old affine ring
-/

section Principal

open Proj Koszul

namespace Cover

variable {ι K R : Type} [LinearOrder ι] [Fintype ι] [Field K] [CommRing R] [Algebra K R]
  {p : ι → R} (C : Cover K p) (a : C.Index) (i : ι)

theorem pull_new (b : C.Index) (j : ι) :
    C.insertCoord a i (p i)^(C.d+1) * (C.pull a i (value p i (C.formula (C.idx b j)))).val =
    C.insertCoord a i (C.coeff b) * C.insertCoord a i (p j) := by
  have h := congrArg (C.toAmbient a i) (scale_basic p i (C.degree (C.idx b j)))
  rw [map_mul,map_pow,toAmbient_incl,toAmbient_incl] at h
  rw [← map_mul,← new_idx]
  exact h.symm

theorem scaled (b : C.Index) (j : ι) :
    C.pull a i (C.evalOn i a) * C.ratio a i b j = C.pull a i (value p i (C.formula (C.idx b j))) := by
  apply Subtype.ext
  apply ((C.unit_axis a i).pow (C.d+1)).mul_left_cancel
  change _ * ((C.pull a i (C.evalOn i a)).val * (C.ratio a i b j).val) = _
  rw [pull_new,← ratio_clear C a i b j,← pull_scale C a i a,pow_succ]
  ring

theorem inverts : IsUnit (C.pull a i (C.evalOn i a)) := by
  let I := Ideal.span {C.pull a i (C.evalOn i a)}
  have hh : Ideal.span (Set.range (fun t => value p i (C.formula t))) ≤ I.comap (C.pull a i) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨t,rfl⟩
    change C.pull a i (value p i (C.formula t)) ∈ I
    rw [← C.idx_inv t,← scaled]
    exact I.mul_mem_right _ (Ideal.subset_span rfl)
  rw [C.basepoint_free] at hh
  have hm : C.pull a i 1 ∈ I := hh (show (1:Ring K p i) ∈ ⊤ from trivial)
  rw [map_one] at hm
  exact isUnit_iff_dvd_one.mpr (Ideal.mem_span_singleton.mp hm)

theorem lifted (x : C.target a i) : Cleared (C.pull a i) (C.evalOn i a) x := by
  refine clear_ring _ _ (fun t u hu => ?_) x
  obtain rfl := eq_basic hu
  refine ⟨1,value p i (C.formula t),?_⟩
  rw [pow_one,← C.idx_inv t]
  exact (C.scaled _ _ _ _).symm

theorem killed (x : Ring K p i) (h : C.pull a i x = 0) :
    ∃ k : ℕ, C.evalOn i a ^ k * x = 0 := by
  let u := coord p (basic i) i
  obtain ⟨n,r,hr,rfl⟩ := represent p i x
  let y := aeval p r
  have hz : C.insertCoord a i y = C.insertCoord a i 0 := by
    have he := congrArg (C.toAmbient a i) (scale_basic p i hr)
    rw [map_mul,toAmbient_incl] at he
    change _ = _ * (C.pull a i (value p i r)).val at he
    rw [h] at he
    simpa only [Subalgebra.coe_zero,mul_zero,map_zero] using he
  obtain ⟨k,hk⟩ := IsLocalization.Away.exists_of_eq (prodAt C.new (C.cell a i).val) hz
  rw [prod_basic,new_idx,mul_zero] at hk
  have he := congrArg (incl p (basic i)) hk
  simp only [map_mul,map_pow,map_zero] at he
  change (incl p (basic i) (aeval p (C.form a)) * u)^k * incl p (basic i) (aeval p r) = 0 at he
  rw [scale_basic p i (C.homogeneous a),scale_basic p i hr] at he
  refine ⟨k,Subtype.ext ?_⟩
  apply ((unit p (basic i) (at_basic i)).pow ((C.d+1)*k+n)).mul_left_cancel
  change u^((C.d+1)*k+n) * ((value p i (C.form a)).val^k * (value p i r).val) = _ * 0
  rw [mul_zero,← he,pow_add,pow_mul,pow_succ]
  ring

theorem principal : Proper.Localized (C.pull a i).toRingHom (C.evalOn i a) :=
  ⟨C.inverts a i,C.lifted a i,C.killed a i⟩

end Cover

end Principal

end SharpPeriods.SmoothProj
