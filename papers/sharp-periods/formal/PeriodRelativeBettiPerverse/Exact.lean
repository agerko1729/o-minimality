module

public import PeriodRelativeBettiPerverse.Near
public import PeriodRelativeBetti.Extension
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

/-!
# Exact sequences of sheaves preserve finite local systems
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Perverse

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf Set Filter
open scoped Classical Topology

variable {K : Type} [Field K] {T : TopCat.{0}} {A B C D E : Sh K T}

def ExactPair (a : A ⟶ B) (b : B ⟶ C) := ∀ x : T,
  Function.Exact ((fiber K x).map a).hom ((fiber K x).map b).hom

theorem of_exact {S : ShortComplex (Sh K T)} (h : S.Exact) : ExactPair S.f S.g := by
  intro x
  exact LinearMap.exact_iff.mpr (h.map (fiber K x)).moduleCat_range_eq_ker.symm

variable (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E)
  (ab : ExactPair a b) (bc : ExactPair b c) (cd : ExactPair c d)

include ab bc cd in
theorem five (hA : LocalSystem A) (hB : LocalSystem B) (hD : LocalSystem D) (hE : LocalSystem E) :
    LocalSystem C := by
  intro x
  obtain ⟨ha,r,hr⟩ := hA x
  obtain ⟨hb,s,hs⟩ := hB x
  obtain ⟨hd,u,hu⟩ := hD x
  obtain ⟨he,v,hv⟩ := hE x
  let _ := ha
  let _ := hb
  let _ := hd
  let _ := he
  have hc : FiniteDimensional K (stalk C x) :=
    Extension.finite ((fiber K x).map b).hom ((fiber K x).map c).hom (LinearMap.exact_iff.mp (bc x)).le
  obtain ⟨t⟩ := exists_frame C x
  refine ⟨hc,t,?_⟩
  filter_upwards [hr,hs,hu,hv,r.natural s a,s.natural t b,t.natural u c,u.natural v d]
    with y h₁ h₂ h₄ h₅ w₁ w₂ w₃ w₄
  let X := fiber K x
  let Y := fiber K y
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (X.map a).hom (X.map b).hom (X.map c).hom (X.map d).hom
    (Y.map a).hom (Y.map b).hom (Y.map c).hom (Y.map d).hom
    (r.atY y).hom (s.atY y).hom (t.atY y).hom (u.atY y).hom (v.atY y).hom
    (congrArg ModuleCat.Hom.hom w₁) (congrArg ModuleCat.Hom.hom w₂)
    (congrArg ModuleCat.Hom.hom w₃) (congrArg ModuleCat.Hom.hom w₄)
    (ab x) (bc x) (cd x) (ab y) (bc y) (cd y)
    ((ConcreteCategory.isIso_iff_bijective _).mp h₁).2
    ((ConcreteCategory.isIso_iff_bijective _).mp h₂)
    ((ConcreteCategory.isIso_iff_bijective _).mp h₄)
    ((ConcreteCategory.isIso_iff_bijective _).mp h₅).1

end SharpPeriods.RelativeBetti.Perverse
