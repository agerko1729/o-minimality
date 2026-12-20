module

public import PeriodPerverseMorphisms.Descent
public import PeriodMixedStrictness

@[expose] public section

/-!
# The linear map on Betti fibers is independent of both realizations
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.PerverseMorphisms

open GeometricPeriods AlgebraicBundle HodgeComparison HodgeBundles AnalyticComparison PerversePeriods
attribute [local instance] HasDerivedCategory.standard
variable {S : Schemes.Space} [Smooth S.hom] {P Q R : Pair S} {d : ℤ}
  (A : Realization P d) (B : Realization Q d)

open TopologicalSpace Opposite RelativeBetti.Coefficients
local notation "T" => RelativeBetti.Image.space S
local notation "R₀" => RelativeBetti.Rational.forget T
variable {U : Opens (Schemes.Point S)} {x : Schemes.Point S} (hx : x ∈ U)
variable (f : arrow A B) (g : higher P ⟶ higher Q)

abbrev V (P : Pair S) := MixedComparison.V P

def onBetti (x : Schemes.Point S) : V P x →ₗ[ℂ] V Q x :=
  (B.image.identify.toDR x).symm.toLinearMap.comp ((Map.fiber f.val x).comp (A.image.identify.toDR x).toLinearMap)

theorem fractions (x : Schemes.Point S) (v : Fibre A.M x) :
    v ∈ MixedComparison.rational A.image x ↔
      (A.image.identify.toDR x).symm v ∈ RationalHodge.fractions (P.lattice.carrier x) := by
  simp only [MixedComparison.rational,MixedComparison.integral,mem_ofPred_eq,mem_preimage,
    RationalHodge.fractions,map_nsmul]
  rfl

theorem rational (h : OverQ A B f) (x : Schemes.Point S) :
    MapsTo (onBetti A B f x) (P.lattice.carrier x) (RationalHodge.fractions (Q.lattice.carrier x)) := by
  intro a ha
  apply (fractions B x _).mp
  apply h x
  apply (fractions A x _).mpr
  change (A.image.identify.toDR x).symm (A.image.identify.toDR x a) ∈ _
  rw [LinearEquiv.symm_apply_apply]
  exact RationalHodge.integral _ ha

def Realizes (x : Schemes.Point S) (u : V P x →ₗ[ℂ] V Q x) :=
  ∀ b, u (atFiber P x b).val = (atFiber Q x (onStalk g x b)).val

theorem identifies (x : Schemes.Point S) (e : Compares A B f (qMap P Q d g)) :
    Realizes g x (onBetti A B f x) := by
  intro b
  have h := (stalk_iff _ _ _ _).mp ((links _ _ _ _).mp e) x b
  exact (congrArg (B.image.identify.toDR x).symm h).trans ((B.image.identify.toDR x).symm_apply_apply _)

theorem determines (x : Schemes.Point S) {u v : V P x →ₗ[ℂ] V Q x}
    (e : Realizes g x u) (h : Realizes g x v) : u = v := by
  refine RationalHodge.determines (P.lattice.full x) fun a ha => ?_
  let D := GeometricGlobal.image P 0
  have he : D.identify.toDR x a ∈ MixedComparison.rational D x := by
    use 1,by decide
    rw [one_smul]
    change (D.identify.toDR x).symm (D.identify.toDR x a) ∈ P.lattice.carrier x
    rwa [LinearEquiv.symm_apply_apply]
  obtain ⟨b,hb⟩ := (rational_range D x).symm ▸ he
  rw [← show (atFiber P x b).val = a from (D.identify.toDR x).injective hb]
  exact (e b).trans (h b).symm

theorem intrinsic (x : Schemes.Point S) : ∃! u : V P x →ₗ[ℂ] V Q x, Realizes g x u := by
  let A := PerversePeriods.canonical P 0
  let B := PerversePeriods.canonical Q 0
  obtain ⟨f,hf,_⟩ := comparison A B (qMap P Q 0 g)
  have e := identifies A B f g x hf
  exact ⟨onBetti A B f x,e,fun _ hu => determines g x hu e⟩

def response (x : Schemes.Point S) := (intrinsic g x).choose

theorem responds (x : Schemes.Point S) (h : Compares A B f (qMap P Q d g)) :
    onBetti A B f x = response g x := (intrinsic g x).choose_spec.2 _ (identifies A B f g x h)

end SharpPeriods.PerverseMorphisms
