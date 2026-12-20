module

public import PeriodRelativeBettiSingle.Resolve
public import PeriodRelativeBettiResolve.Classes
public import PeriodSchemes.Quotient

@[expose] public section

/-!
# From points of an affine algebra over K to actual scheme fibers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Single

open scoped BigOperators

open Set CategoryTheory Schemes Cycles.Chains
open scoped AffineRings Schemes

variable (K R : Type) [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R]
  [Algebra K R] [IsScalarTower ℂ K R]

abbrev proj : affine R ⟶ affine K := specMap (IsScalarTower.toAlgHom ℂ K R)
abbrev mark := cut (⊤ : Ideal R)

theorem empty : range (along (mark R)) = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro _ ⟨z,_⟩
  let f := algebraMapOf z
  have h : (0 : R ⧸ (⊤ : Ideal R)) = 1 := Subsingleton.elim _ _
  exact zero_ne_one ((map_zero f).symm.trans ((congrArg f h).trans (map_one f)))

theorem eqn (x : Character K) (y : Character R) :
    (rings K R).projection (0 : Fin 1) y = x ↔ along (proj K R) (specMap y) = specMap x := by
  change y.comp (IsScalarTower.toAlgHom ℂ K R) = x ↔ _ ≫ _ = _
  rw [proj,← spec_comp,spec_inj.eq_iff]

variable (k : ℕ) (x : Character K)

abbrev system := (bundle K R).fiber x
abbrev point := Pair.Base.goal (proj K R) (specMap x)
abbrev part := Pair.Base.part (i := mark R) (proj K R) (specMap x)

def homeo : space K R x ≃ₜ point K R x := (affineHomeo R).subtype (eqn K R x)

theorem blank : part K R x = ∅ := by unfold part Pair.Base.part;rw [empty,preimage_empty]

theorem fiber : Pair.Resolves (system K R x) (part K R x) (convert _ (homeo K R x)) k :=
  converts _ k (homeo K R x) (blank K R x)

def classes : (system K R x).H k ≃ betti (proj K R) (mark R) (specMap x) k :=
  (fiber K R k x).classes.trans (Schemes.identify _ _ _ _).symm

def linear : (system K R x).Betti k ≃ₗ[ℂ] betti (proj K R) (mark R) (specMap x) k :=
  (fiber K R k x).linear.trans (((Cycles.Transport.singular k).mapIso
    (pointIso (proj K R) (mark R) (specMap x))).symm.toLinearEquiv)

theorem linear_apply (v : (system K R x).H k) : linear K R k x ((system K R x).identify k v) = classes K R k x v :=
  congrArg (Schemes.identify (proj K R) (mark R) (specMap x) k).symm ((fiber K R k x).linear_apply v)

def actual : space K R x ≃ₜ Pair.pointSpace (Schemes.fiber (proj K R) (specMap x)) :=
  (homeo K R x).trans (fiberHomeo _ _).symm

theorem image (z : Chain (space K R x) k) (h : IsCycle ∅ k z) :
    Represents (range (along (fiberMap (proj K R) (specMap x) (mark R)))) k
      (mapping (asMap (actual K R x)) k z)
      (classes K R k x ((system K R x).project k (lift _ k z h))) := by
  have he := (represents (system K R x) k (homeo K R x) (blank K R x) z h).map
    (pointIso (proj K R) (mark R) (specMap x)).inv
  rw [← mapping_comp] at he
  exact he

end SharpPeriods.Hyperdescent.Single
