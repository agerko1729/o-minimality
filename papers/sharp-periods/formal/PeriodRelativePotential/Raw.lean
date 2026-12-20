module

public import PeriodPureLocal
public import PeriodDeligneIntrinsic

@[expose] public section

/-!
# Relative cocycles and changes of primitive vanishing at every mark
-/

noncomputable section

namespace SharpPeriods.RelativePotential

open Set Filter CategoryTheory
open scoped Topology Classical
open Deligne DeligneComplex DeligneDiagram DeligneColumns AlgebraicBundleDiagram
open AlgebraicBundleSheet Cycles.Chains PureCup PureDisk
open scoped AffineRings
set_option autoImplicit false
variable {m : ℕ} (S : Rings ℂ (Cech.shape m)) (E : S.Presentation)
  {Y : TopCat.{0}} {M : Set Y} {U : Cech.Cover Y m} (T : U.Atlas M S.space)



open DeligneRational (dual)
def RepresentsForm (f : Raw Y 1) (x : dual M 1) :=
  ∀c y,Represents M 1 c y → extend f c=x y

theorem RepresentsForm.absolute {f : Raw Y 1} {x : dual M 1} (a : RepresentsForm f x) :
    Reads f (DelignePairWeights.pull M 1 x) := fun c _ u => a c _ (DelignePairWeights.same M u)

theorem RepresentsForm.unique {f : Raw Y 1} {x y : dual M 1} (a : RepresentsForm f x) (t : RepresentsForm f y) : x=y := by
  apply LinearMap.ext
  intro v
  obtain ⟨c,h⟩ := Cycles.Chains.representative M 1 v
  exact (a c v h).symm.trans (t c v h)

def coeff (f : RelativeBetti.Kronecker.Cocycles (DeligneRational.S M 1)) : Raw Y 1 :=
  fun σ => f.val (rel M 1 (atom σ))

theorem evaluation (f : RelativeBetti.Kronecker.Cocycles (DeligneRational.S M 1)) :
    RepresentsForm (coeff f) (DeligneRational.functional M 1 f) := by
  have e : extend (coeff f)=f.val.comp (rel M 1) := ext_atoms fun σ => extend_atom _ σ
  intro c y h
  rw [e];exact (DeligneRational.evaluation M 1 f h).symm

theorem RepresentsForm.add {f g : Raw Y 1} {x y : dual M 1} (a : RepresentsForm f x) (b : RepresentsForm g y) :
    RepresentsForm (f+g) (x+y) := by
  have e : extend (f+g)=extend f+extend g := ext_atoms fun σ => by simp
  intro c z h
  rw [e,LinearMap.add_apply,a c z h,b c z h];rfl

theorem increment (p : Y → ℂ) (t : ∀ x∈M,p x=0) : RepresentsForm (delta p) (0:dual M 1) := by
  intro c y h
  rw [change_diff,d_eval,LinearMap.comp_apply,LinearMap.zero_apply]
  refine supported_ext (g:=0) ?_ (boundary_relative M 0 h)
  intro σ hσ
  rw [extend_atom,LinearMap.zero_apply]
  exact t _ (hσ _)


end SharpPeriods.RelativePotential
