module

public import PeriodSmoothProjective.Localize

@[expose] public section

/-!
# The standard smooth cover and its principal intersections
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj

open scoped BigOperators

open MvPolynomial

/-!
## Standard smoothness of every chart of the new projective embedding
-/

section Smoothness

open Koszul Algebra Proj

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]

def localization (f : R →ₐ[K] B) {q : R} (h : Proper.Localized f.toRingHom q) :
    Localization.Away q ≃ₐ[K] B := by
  let : Algebra R B := f.toRingHom.toAlgebra
  have : IsScalarTower K R B := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  have : IsLocalization.Away q B := h.away _ _
  exact (IsLocalization.algEquiv (Submonoid.powers q) (Localization.Away q) B).restrictScalars K

theorem bijective (f : R →ₐ[K] B) {q : R} (h : Proper.Localized f.toRingHom q) (hu : IsUnit q) :
    Function.Bijective f := by
  constructor
  · intro x y he
    obtain ⟨n,hn⟩ := h.kill (x-y) (by change f (x-y) = 0; rw [map_sub,he,sub_self])
    exact sub_eq_zero.mp ((hu.pow n).mul_left_cancel (hn.trans (mul_zero _).symm))
  · intro x
    obtain ⟨n,y,hy⟩ := h.lift x
    obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp (hu.pow n)
    refine ⟨d*y,?_⟩
    change f y = f q^n*x at hy
    rw [map_mul,hy,← mul_assoc,← map_pow,← map_mul,mul_comm d,hd,map_one,one_mul]

variable {ι : Type} [LinearOrder ι] (p : ι → R)

theorem smaller (i j : ι) (h : IsUnit (value (K := K) p i (X j)))
    [IsStandardSmooth K (Ring K p j)] : IsStandardSmooth K (Ring K p i) := by
  let X := Proj.atlas K p
  let S := basic i
  let T := basic j
  let U := Sheaves.join S T
  have hu : IsUnit (X.factor S T) := by
    change IsUnit (∏ t ∈ {j}, affine K p _ t)
    rw [Finset.prod_singleton,← Proj.eval_X]
    exact h
  have : IsStandardSmooth K (chart K p U) := away (X.res (Sheaves.right S T))
    (Proper.localizes (Proj.localized K p) (Sheaves.right S T))
  let f := X.res (Sheaves.left S T)
  have hf := bijective f (Proper.localizes_join (Proj.localized K p) S T U rfl _) hu
  exact IsStandardSmooth.of_algEquiv (AlgEquiv.ofBijective f hf).symm

namespace Cover

variable [Fintype ι] {p} (C : Cover K p) (a : C.Index) (i : ι)

theorem owner_smooth : IsStandardSmooth K (C.target a (C.owner a)) := by
  have : IsStandardSmooth K (Localization.Away (C.evalOn (C.owner a) a)) := C.standard a
  exact IsStandardSmooth.of_algEquiv (localization (C.pull a (C.owner a)) (C.principal a (C.owner a)))

theorem owner_unit : IsUnit (value (K := K) C.new (C.idx a i) (X (C.idx a (C.owner a)))) := by
  rw [value_X]
  change IsUnit (C.ratio a i a (C.owner a))
  rw [← C.pull_X]
  exact isUnit_of_dvd_unit (map_dvd _ (map_dvd _ (C.divides a))) (C.inverts a i)

theorem smooth : SmoothProj.Standard K C.new := by
  intro t
  rw [← C.idx_inv t]
  have := C.owner_smooth (C.patch t)
  exact smaller C.new _ _ (C.owner_unit (C.patch t) (C.axis t))

end Cover

end Smoothness

/-!
## Identifying every intersection after re-embedding with an old principal open
-/

section Refines

open Koszul Proj

namespace Cover

variable {ι K R : Type} [LinearOrder ι] [Fintype ι] [Field K] [CommRing R] [Algebra K R]
  {p : ι → R} (C : Cover K p) (a : C.Index) (i : ι) {S T : Face C.Dim}

def openFunction (i : ι) (S : Face C.Dim) := ∏ t ∈ S.val, value p i (C.formula t)

theorem le_cell (h : C.idx a i ∈ S.val) : C.cell a i ≤ S := Finset.singleton_subset_iff.mpr h

def compare (h : C.idx a i ∈ S.val) : Ring K p i →ₐ[K] chart K C.new S :=
  (res K C.new (C.le_cell a i h)).comp (C.pull a i)

theorem compare_X (h : C.idx a i ∈ S.val) (j : ι) :
    C.compare a i h (value p i (X j)) = frac K C.new S (C.idx a j) (C.idx a i) h := by
  rw [compare,AlgHom.comp_apply,pull_X,ratio,res_frac]

theorem compare_res (h : C.idx a i ∈ S.val) (g : S ≤ T) (x : Ring K p i) :
    res K C.new g (C.compare a i h x) = C.compare a i (g h) x :=
  res_comp K C.new (C.le_cell a i h) g (C.pull a i x)

theorem compare_product (S : Face C.Dim) :
    C.pull a i (C.openFunction i S) = (C.pull a i (C.evalOn i a))^S.val.card *
      (Proj.atlas K C.new).factor (C.cell a i) S := by
  have he (t : C.Dim) : C.pull a i (value p i (C.formula t)) =
      (C.pull a i (C.evalOn i a)) * affine K C.new (C.cell a i) t := by
    rw [← C.idx_inv t,← scaled]
    simp only [ratio,affine,cell,pivot_basic]
  unfold openFunction
  rw [map_prod]
  simp only [he,Finset.prod_mul_distrib,Finset.prod_const]
  rfl

theorem compares (h : C.idx a i ∈ S.val) :
    Proper.Localized (C.compare a i h).toRingHom (C.openFunction i S) := by
  have hd : C.evalOn i a ∣ C.openFunction i S := by
    have hh := Finset.dvd_prod_of_mem (fun t => value p i (C.formula t)) h
    rwa [value_idx,value_self,mul_one] at hh
  exact composite (C.principal a i) (Proper.localizes (Proj.localized K C.new) (C.le_cell a i h))
    hd (C.compare_product a i S)

theorem same_ratios (h : C.idx a i ∈ S.val) (b : C.Index) (j : ι) (g : C.idx b j ∈ S.val) (k : ι) :
    C.compare a i h (value p i (X k)) * C.compare b j g (value p j (X i)) =
      C.compare b j g (value p j (X k)) := by
  simp only [compare_X]
  apply Subtype.ext
  apply ((unit C.new S h).mul (unit C.new S g)).mul_right_cancel
  change (Proj.ratio _ _ _ _ h * Proj.ratio _ _ _ _ g) * (coord _ _ _ * coord _ _ _) =
    Proj.ratio _ _ _ _ g * (coord _ _ _ * coord _ _ _)
  rw [mul_mul_mul_comm,clear,clear,mul_left_comm,clear]
  simp only [coord,new_idx,map_mul]
  ring

end Cover

end Refines

end SharpPeriods.SmoothProj
