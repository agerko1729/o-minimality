module

public import PeriodRelativeBetti.Kronecker
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

@[expose] public section

/-!
# Naturality of the Kronecker pairing and the cochain complex
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits Module Opposite

namespace Kronecker

variable {R : Type} [CommRing R]

abbrev D (X : ModuleCat.{0} R) := ModuleCat.of R (Dual R X)

abbrev transpose {X Y : ModuleCat.{0} R} (f : X ⟶ Y) : D Y ⟶ D X :=
  ModuleCat.ofHom f.hom.dualMap

theorem transpose_comp {X Y Z : ModuleCat.{0} R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    transpose (f ≫ g) = transpose g ≫ transpose f := by ext t x; rfl

theorem transpose_zero (X Y : ModuleCat.{0} R) : transpose (0 : X ⟶ Y) = 0 := by
  ext t x
  change t 0 = 0
  exact map_zero _

variable {S T : Short R} (f : S ⟶ T)

def mapped (x : Closed S) : Closed T :=
  ⟨f.τ₂ x.val,by
    have h := ConcreteCategory.congr_hom f.comm₂₃ x.val
    change T.g.hom (f.τ₂ x.val) = f.τ₃.hom (S.g.hom x.val) at h
    rw [show S.g.hom x.val = 0 from x.2,map_zero] at h
    exact h⟩

theorem cls_eq (x : Closed S) : cls S x = S.homologyπ (S.moduleCatCyclesIso.inv x) :=
  (ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_π x).symm

theorem class_map (x : Closed S) : ShortComplex.homologyMap f (cls S x) = cls T (mapped f x) := by
  have h : ShortComplex.cyclesMap f (S.moduleCatCyclesIso.inv x) =
      T.moduleCatCyclesIso.inv (mapped f x) := by
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    have e := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i f) (S.moduleCatCyclesIso.inv x)
    exact e.trans ((congrArg f.τ₂ (ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles x)).trans
      (ConcreteCategory.congr_hom T.moduleCatCyclesIso_inv_iCycles (mapped f x)).symm)
  rw [cls_eq,cls_eq,← h]
  exact ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality f) _

def dualMap : dual T ⟶ dual S where
  τ₁ := transpose f.τ₃
  τ₂ := transpose f.τ₂
  τ₃ := transpose f.τ₁
  comm₁₂ := by
    change transpose _ ≫ transpose _ = transpose _ ≫ transpose _
    rw [← transpose_comp,← transpose_comp,f.comm₂₃]
  comm₂₃ := by
    change transpose _ ≫ transpose _ = transpose _ ≫ transpose _
    rw [← transpose_comp,← transpose_comp,f.comm₁₂]

theorem natural (a : (dual T).homology) (x : S.homology) :
    pair S (ShortComplex.homologyMap (dualMap f) a) x = pair T a (ShortComplex.homologyMap f x) := by
  obtain ⟨a,rfl⟩ := onto (dual T) a
  obtain ⟨x,rfl⟩ := onto S x
  rw [class_map,class_map,eval,eval]
  rfl

variable (K : ChainComplex (ModuleCat.{0} R) ℕ)

def cochain : CochainComplex (ModuleCat.{0} R) ℕ where
  X i := D (K.X i)
  d i j := transpose (K.d j i)
  shape i j h := by rw [K.shape j i h,transpose_zero]
  d_comp_d' _ _ _ _ _ := by rw [← transpose_comp,K.d_comp_d,transpose_zero]

def cochainMap {K L : ChainComplex (ModuleCat.{0} R) ℕ} (g : K ⟶ L) : cochain L ⟶ cochain K where
  f i := transpose (g.f i)
  comm' i j _ := by change transpose _ ≫ transpose _ = transpose _ ≫ transpose _; rw [← transpose_comp,← transpose_comp,g.comm]

def cochainFunctor : (ChainComplex (ModuleCat.{0} R) ℕ)ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℕ where
  obj L := cochain L.unop
  map g := cochainMap g.unop
  map_id _ := by ext i t; rfl
  map_comp _ _ := by ext i t; rfl

theorem coincides (k : ℕ) : (cochain K).sc k = dual (K.sc k) := rfl

def evaluate (k : ℕ) : (cochain K).homology k →ₗ[R] Dual R (K.homology k) := pair (K.sc k)

theorem evaluate_natural {L : ChainComplex (ModuleCat.{0} R) ℕ} (g : K ⟶ L) (k : ℕ)
    (a : (cochain L).homology k) (x : K.homology k) :
    evaluate K k (HomologicalComplex.homologyMap (cochainMap g) k a) x =
      evaluate L k a (HomologicalComplex.homologyMap g k x) :=
  natural ((HomologicalComplex.shortComplexFunctor _ _ k).map g) a x

end Kronecker

end SharpPeriods.RelativeBetti
