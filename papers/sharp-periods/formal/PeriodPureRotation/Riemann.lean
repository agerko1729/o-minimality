module

public import PeriodPureDegeneration.Polarization

@[expose] public section

/-! # Riemann forms and polarized Hodge structures of weight one -/

noncomputable section

open Set Function
open scoped Classical ComplexOrder
namespace SharpPeriods.PureRotation
open RationalHodge FiniteHodge PureDegeneration Hodge.Decomposition
variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (h : Hodge.Full L)

abbrev cc := conjugate h
abbrev bar (U : Submodule ℂ V) := U.comap (cc h)

theorem equiv_bar (U : Submodule ℂ V) : Nonempty (U ≃ₗ[ℂ] bar h U) := by
  have := finite h
  let b := (Module.finBasis ℂ U).equivFun.symm
  let Λ : Set U := range fun a => b (Hodge.intVector a)
  have l : Hodge.Full Λ := ⟨_,b,rfl⟩
  let g : U →ₗ[ℂ] V := (cc h).comp (U.subtype.comp (cc l))
  have m (x) : g x ∈ bar h U := by
    change cc h (cc h (cc l x).val) ∈ U
    rw [involution];exact (cc l x).prop
  let f := g.codRestrict (bar h U) m
  refine ⟨LinearEquiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y e
    exact (involution l).injective (Subtype.ext ((involution h).injective (congrArg Subtype.val e)))
  intro y
  let z : U := ⟨cc h y.val,y.prop⟩
  refine ⟨cc l z,Subtype.ext ?_⟩
  change cc h (cc l (cc l z)).val = y.val
  rw [involution]
  exact involution h _

/-- The weight-one Hodge–Riemann conditions on the upper half of cohomology. -/
structure Riemann (U : Submodule ℂ V) (B : Bil V) : Prop where
  half : Module.finrank ℂ V = 2 * Module.finrank ℂ U
  integral : ∀ x∈L,∀ y∈L, B x y ∈ ZC
  skew : ∀ x y,B x y = -B y x
  real : ∀ x y,star (B x y) = B (cc h x) (cc h y)
  isotropic : ∀ x∈U,∀ y∈U,B x y=0
  positive : ∀ x∈U,x ≠ 0 → 0 < Complex.I * B x (cc h x)

variable {h} {U : Submodule ℂ V} {B : Bil V} (b : Riemann h U B)
include b

theorem Riemann.opposed : IsCompl U (bar h U) := by
  have := finite h
  have t : Disjoint U (bar h U) := by
    apply Submodule.disjoint_def.mpr
    intro x a e
    by_contra n
    have p := b.positive x a n
    rw [b.isotropic _ a _ e,mul_zero] at p
    exact lt_irrefl _ p
  have d := Submodule.finrank_sup_add_finrank_inf_eq U (bar h U)
  rw [t.eq_bot,finrank_bot,add_zero,←(equiv_bar h U).some.finrank_eq,←two_mul,←b.half] at d
  exact IsCompl.of_eq t.eq_bot (Submodule.eq_top_of_finrank_eq d)

end SharpPeriods.PureRotation
end

noncomputable section

open Set Function
open scoped Classical ComplexOrder
namespace SharpPeriods.PureRotation
open RationalHodge FiniteHodge PureDegeneration Hodge.Decomposition
variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (h : Hodge.Full L)

namespace Riemann
variable {h} {U : Submodule ℂ V} {B : Bil V} (b : Riemann h U B)

include b

theorem lower (x y : V) (u : x∈bar h U) (v : y∈bar h U) : B x y = 0 := by
  have t := (b.real x y).trans (b.isotropic _ u _ v)
  exact star_injective (t.trans (star_zero _).symm)

def hodge : HodgeStructure V 1 where
  conjugate := cc h
  invol := involution h
  B := B
  real := b.real
  symmetric x y := by rw [pow_one,neg_one_mul,b.skew]
  H := ![bar h U,U]
  spans := by
    let E := ![bar h U,U]
    have u := le_iSup E 1
    have v := le_iSup E 0
    exact top_unique (b.opposed.sup_eq_top ▸ sup_le u v)
  conjugation i x a := by
    fin_cases i
    · exact a
    change cc h (cc h x) ∈ U;rw [involution];exact a
  pairs i j a x u y v := by
    fin_cases i <;> fin_cases j
    · exact b.lower x y u v
    · exact (a rfl).elim
    · exact (a rfl).elim
    exact b.isotropic x u y v
  positive i x u n := by
    fin_cases i
    · change 0 < Complex.I^(-1:ℤ) * B x (cc h x)
      have e : cc h x ≠ 0 := fun a => n ((involution h).injective (a.trans (map_zero _).symm))
      have t := b.positive _ u e
      rw [involution,b.skew] at t
      rw [zpow_neg_one,Complex.inv_I,neg_mul,←mul_neg]
      exact t
    change 0 < Complex.I^(1:ℤ) * B x (cc h x)
    rw [zpow_one]
    exact b.positive x u n

theorem tail : b.hodge.pure.tail 1 = U := by
  let E := b.hodge.pure.H
  refine le_antisymm (iSup_le fun i => iSup_le fun t => ?_)
    (le_iSup₂ (f:=fun i (_:1 ≤ i.val) => E i) 1 le_rfl)
  have e : i=1 := by fin_cases i
                     · exact (Nat.not_succ_le_zero 0 t).elim
                     · rfl
  subst i;exact le_rfl

variable (F : ℤ → Submodule ℂ V) (a : ∀j≤0,F j = ⊤) (c : F 1 = U) (e : ∀j,1<j → F j=⊥)

def polarization : Polarized h 1 F where
  depth := 1
  shift := 0
  weight := rfl
  H := b.hodge
  real := rfl
  integral := b.integral
  steps j := by
    by_cases t : j ≤ 0
    · rw [a j t,show MixedStrictness.level 1 0 j = 0 by unfold MixedStrictness.level;omega,
        MixedStrictness.tail_first]
    by_cases v : 1<j
    · rw [e j v,show MixedStrictness.level 1 0 j = 1+1 by unfold MixedStrictness.level;omega,
        MixedStrictness.tail_last]
    have eq : j=1 := by omega
    rw [eq,c,show MixedStrictness.level 1 0 1=1 from rfl,tail]

end Riemann
end SharpPeriods.PureRotation
