module

public import PeriodMixedStalks.Differentiation

@[expose] public section

/-!
# Freeness of the cokernel of a horizontal map at each complex point
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeBundles AlgebraicBundleFree.Stalks
variable {X : Schemes.Space} [Smooth X.hom] {M N : X.left.Modules}
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
  {F : Connection M} {G : Connection N} {f : M ⟶ N}

/-- Apply the local differential freeness criterion to the quotient
module. The source need not be locally free or of finite type. -/
theorem free_cokernel (hf : RationalMorphism.Flat G F f) (p : FieldPoint X ℂ) :
    Module.Free p.ring (Cokernel f p.center) := by
  obtain ⟨U,h,_,hU⟩ := Op.standard (X := X) ⊤ p.center trivial
  let _ := Frame.nontrivial h
  obtain ⟨n,t,d,hc⟩ := Variation.SmoothBase.standard_coordinates (Op.ring U)
  let q := p.onRing U h
  let u := Variation.Coordinates.centered t q
  let c := hc.center q
  let I := (U.property.primeIdealOf ⟨p.center,h⟩).asIdeal
  let _ := X.left.presheaf.algebra_section_stalk (⟨p.center,h⟩ : U.val)
  have _ : IsLocalization.AtPrime p.ring I := U.property.isLocalization_stalk ⟨p.center,h⟩
  have _ : IsNoetherianRing p.ring := IsLocalization.isNoetherianRing I.primeCompl p.ring
    (Algebra.FiniteType.isNoetherianRing ℂ (Op.ring U))
  let _ := base p.center U h
  choose v hv using fun i => extend p.center U h (fun _ => rfl) (d i)
  let s := Stalk.scalar p.center h ∘ u
  have hs : Ideal.span (range s) = IsLocalRing.maximalIdeal p.ring :=
    AlgebraicBundleFree.parameters q I (p.stalk_prime U h) c (Variation.Coordinates.vanishes q)
  have hd (i j) : v i (s j) = if i=j then 1 else 0 := by
    rw [show s j = Stalk.scalar p.center h (u j) from rfl,hv]
    have he := c.dual i j
    change d i (u j) = _ at he
    rw [he]
    split <;> simp [*]
  exact AlgebraicBundleFree.free v s hs hd (stable f _ hf U h v (fields _ U h (fun _ => rfl) d v hv))

end SharpPeriods.MixedStalks
