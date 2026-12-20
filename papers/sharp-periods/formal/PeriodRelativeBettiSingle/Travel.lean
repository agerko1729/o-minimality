module

public import PeriodRelativeBettiSingle.Fiber

@[expose] public section

/-!
# Absolute cycles and transport along arbitrary paths of affine parameters
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Single

open scoped BigOperators

open Set CategoryTheory Schemes Cycles.Chains unitInterval
open scoped AffineRings Schemes

variable (K R : Type) [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R]
  [Algebra K R] [IsScalarTower ℂ K R] (k : ℕ)
  {x y : Character K} (γ : Path x y)

abbrev pair := points (proj K R) (mark R)
abbrev pathSystem := (bundle K R).pull γ ((rings K R).joint γ)
abbrev pathSpace := TopCat.of ((pair K R).along (γ.map continuous_spec))
abbrev pathPart : Set (pathSpace K R γ) := {z | z.val.2 ∈ range (along (mark R))}

def pathHomeo : first (pathSystem K R γ) ≃ₜ pathSpace K R γ :=
  ((Homeomorph.refl I).prodCongr (affineHomeo R)).subtype (fun z => eqn K R (γ z.1) z.2)

theorem clearPath : pathPart K R γ = ∅ := by unfold pathPart;rw [empty];rfl

theorem path : Pair.Resolves (pathSystem K R γ) (pathPart K R γ) (convert _ (pathHomeo K R γ)) k :=
  converts _ k (pathHomeo K R γ) (clearPath K R γ)

theorem entry (t : I) {a : Character K} (ht : γ t = a) (v : (system K R a).H k) :
    (Cycles.Transport.singular k).map
      ((pair K R).includeAt (γ.map continuous_spec) t (congrArg specMap ht))
      (identify (proj K R) (mark R) (specMap a) k (classes K R k a v)) =
    (path K R k γ).classes (((bundle K R).includeAt γ ((rings K R).joint γ) t ht).classes k v) := by
  have he : identify (proj K R) (mark R) (specMap a) k (classes K R k a v) = (fiber K R k a).classes v :=
    (identify (proj K R) (mark R) (specMap a) k).apply_symm_apply _
  rw [he]
  refine Pair.Resolves.natural (fiber K R k a) (path K R k γ) _ _ ?_ v
  intro j
  obtain rfl : j = (0 : Fin 1) := Fin.eq_zero j
  intro z
  rfl

theorem travels (v : (system K R x).H k) (w : (system K R y).H k) :
    (bundle K R).Travels γ k v w ↔
    Schemes.Travels (proj K R) (mark R) k (γ.map continuous_spec) (classes K R k x v) (classes K R k y w) := by
  unfold Schemes.Travels Cycles.Transport.Bundle.Travels
  rw [entry K R k γ 0 γ.source,entry K R k γ 1 γ.target]
  exact ⟨fun ⟨_,h⟩ => congrArg (path K R k γ).classes h,fun h =>
    ⟨(rings K R).joint γ,(path K R k γ).classes.injective h⟩⟩

end SharpPeriods.Hyperdescent.Single
