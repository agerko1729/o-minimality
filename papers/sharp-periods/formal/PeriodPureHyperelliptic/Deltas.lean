module

public import PeriodPureDouble.Algebra
public import PeriodPureTwoRows.Dimensions

@[expose] public section

/-! # Two Laurent differentials and their cohomology -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureHyperelliptic
open PureCurve
open PureDouble LaurentPolynomial

open PureTwoRows

def transpose {R : Type} [AddCommGroup R] [Module ℂ R] :
    ((R × R) × (R × R)) ≃ₗ[ℂ] ((R × R) × (R × R)) where
  toFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  invFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (s t : ℤ)

def deltas := (delta s).prodMap (delta t)
def gaps := (gap s).prodMap (gap t)

def kernels : (deltas s t).ker ≃ₗ[ℂ] ((delta s).ker × (delta t).ker) where
  toFun x := (⟨x.val.1,congrArg Prod.fst x.prop⟩,⟨x.val.2,congrArg Prod.snd x.prop⟩)
  invFun z := ⟨(z.1.val,z.2.val),Prod.ext z.1.prop z.2.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ranges : (deltas s t).range = (gaps s t).ker := by
  apply Submodule.ext
  intro x
  change (∃z:(P×P)×(P×P),(delta s z.1,delta t z.2) = x) ↔ (gap s x.1,gap t x.2) = 0
  have h (r : ℤ) (v : L) : (∃z,delta r z = v) ↔ gap r v = 0 :=
    SetLike.ext_iff.mp (delta_range r) v
  constructor
  · rintro ⟨z,rfl⟩
    exact Prod.ext ((h s _).mp ⟨z.1,rfl⟩) ((h t _).mp ⟨z.2,rfl⟩)
  intro e
  obtain ⟨a,ha⟩ := (h s _).mpr (congrArg Prod.fst e)
  obtain ⟨b,hb⟩ := (h t _).mpr (congrArg Prod.snd e)
  exact ⟨(a,b),Prod.ext ha hb⟩

def cokernels : ((L × L) ⧸ (deltas s t).range) ≃ₗ[ℂ] (Gap s × Gap t) :=
  (Submodule.quotEquivOfEq _ _ (ranges s t)).trans
    ((gaps s t).quotKerEquivOfSurjective (fun x =>
      ⟨(fill s x.1,fill t x.2),Prod.ext (filled s x.1) (filled t x.2)⟩))

theorem dimensions : Dimensions (deltas s t) (Length s + Length t) (Width s + Width t) :=
  ⟨((twist s).sections.prod (twist t).sections).transfer (kernels s t),
    ((Size.coordinates _).prod (Size.coordinates _)).transfer (cokernels s t)⟩

end SharpPeriods.PureHyperelliptic
