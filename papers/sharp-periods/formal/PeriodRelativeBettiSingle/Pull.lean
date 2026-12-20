module

public import PeriodRelativeBettiSingle.Travel

@[expose] public section

/-!
# Arbitrary base changes of the affine family
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Single

open scoped BigOperators

open Set CategoryTheory Schemes Cycles.Chains unitInterval
open scoped AffineRings Schemes

variable (K R : Type) [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R]
  [Algebra K R] [IsScalarTower ℂ K R] {T : Space} (u : T ⟶ affine K)

abbrev character : Point T → Character K := fun s => algebraMapOf (along u s)

theorem character_continuous : Continuous (character K u) :=
  (affineHomeo K).symm.continuous.comp (continuous_along u)

abbrev ordinary := (bundle K R).node (0 : Fin 1)

variable {K R}

theorem ordinary_travels {x y : Character K} (γ : Path x y) (k : ℕ)
    (v : (system K R x).H k) (w : (system K R y).H k) :
    (bundle K R).Travels γ k v w ↔
    (ordinary K R).Travels γ (Cycles.Transport.singular k)
      ((resolves (system K R x) k).classes v) ((resolves (system K R y) k).classes w) := by
  let B := bundle K R
  let h := (rings K R).joint γ
  have he (j : I) {z : Character K} (hj : γ j = z) (a : (B.fiber z).H k) :
      (Cycles.Transport.singular k).map ((ordinary K R).includeAt γ j hj)
        ((resolves (B.fiber z) k).classes a) = (resolves (B.pull γ h) k).classes ((B.includeAt γ h j hj).classes k a) := by
    refine Pair.Resolves.natural (resolves (B.fiber z) k) (resolves (B.pull γ h) k) _ _ ?_ a
    intro i
    obtain rfl : i = (0 : Fin 1) := Fin.eq_zero i
    intro t
    rfl
  unfold Cycles.Transport.Bundle.Travels
  rw [he 0 γ.source,he 1 γ.target]
  exact ⟨fun ⟨_,hw⟩ => congrArg (resolves (B.pull γ h) k).classes hw,
    fun hw => ⟨h,(resolves (B.pull γ h) k).classes.injective hw⟩⟩

variable (K R)

abbrev changed := points (pr₂ (proj K R) u) (pullMap (proj K R) u (mark R))

theorem based (s : Point T) (y : Character R) :
    y ∈ (ordinary K R).locus (character K u s) ↔ specMap y ∈ (pair K R).locus (along u s) := by
  change (rings K R).projection (0 : Fin 1) y = _ ↔ along _ (specMap y) = _
  rw [eqn,show specMap (character K u s) = along u s from (affineHomeo K).apply_symm_apply _]

def pulls : BaseChange (changed K R u) (ordinary K R) (character K u) := by
  let E := geometric (proj K R) (mark R) u
  let e := affineHomeo R
  let v : C({z : Point T × Character R // z.2 ∈ (ordinary K R).locus (character K u z.1)},
    {z : Point T × Point (affine R) // z.2 ∈ (pair K R).locus (along u z.1)}) :=
    ⟨fun z => ⟨(z.1.1,e z.1.2),(based K R u _ _).mp z.2⟩,
      ((continuous_fst.prodMk (e.continuous.comp continuous_snd)).comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨character_continuous K u,⟨e.symm ∘ E.proj,e.symm.continuous.comp E.proj.continuous⟩,?_,?_,E.lift.comp v,fun z => E.into (v z),?_,?_⟩
  · intro s x hx
    apply (based K R u _ _).mpr
    change e (e.symm (E.proj x)) ∈ _
    rw [e.apply_symm_apply]
    exact E.maps s hx
  · intro s x hx
    exact (E.relative s x hx).trans (by change E.proj x ∈ range (along (mark R)) ↔ False;rw [empty];rfl)
  · intro z
    exact (congrArg e.symm (E.after (v z))).trans (e.symm_apply_apply _)
  · intro s x hx y hy he
    exact E.unique _ hx hy (e.symm.injective he)

end SharpPeriods.Hyperdescent.Single
