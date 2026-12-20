module

public import PeriodRelativeBettiSingle.Pull

@[expose] public section

/-!
# Images of ordinary cycles in arbitrary scheme fibers of the affine family
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Single

open scoped BigOperators

open Set CategoryTheory Schemes AlgebraicGeometry Cycles.Chains
open scoped AffineRings Schemes

variable (K R : Type) [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R]
  [Algebra K R] [IsScalarTower ℂ K R] {T : Space} (u : T ⟶ affine K)
  (k : ℕ) (s : Point T) [IsClosedImmersion s.left]

abbrev relative := betti (pr₂ (proj K R) u) (pullMap (proj K R) u (mark R)) s k
abbrev source := system K R (character K u s)

def overClasses : (source K R u s).H k ≃ relative K R u k s :=
  (resolves (source K R u s) k).classes.trans (((pulls K R u).equiv k s).symm.trans (Schemes.identify _ _ _ _).symm)

def overLinear : (source K R u s).Betti k ≃ₗ[ℂ] relative K R u k s :=
  (resolves (source K R u s) k).linear.trans (((pulls K R u).betti k s).symm.toLinearEquiv.trans
    (((Cycles.Transport.singular k).mapIso (pointIso _ _ _)).symm.toLinearEquiv))

theorem over_apply (v : (source K R u s).H k) :
    overLinear K R u k s ((source K R u s).identify k v) = overClasses K R u k s v :=
  congrArg (fun x => (Schemes.identify (pr₂ (proj K R) u) (pullMap (proj K R) u (mark R)) s k).symm
    (((pulls K R u).equiv k s).symm x)) ((resolves (source K R u s) k).linear_apply v)

theorem over_identified (v : (source K R u s).H k) :
    (pulls K R u).equiv k s (Schemes.identify _ _ _ _ (overClasses K R u k s v)) = (resolves (source K R u s) k).classes v := by
  let e := Schemes.identify (pr₂ (proj K R) u) (pullMap (proj K R) u (mark R)) s k
  let f := (pulls K R u).equiv k s
  exact (congrArg f (e.apply_symm_apply _)).trans (f.apply_symm_apply _)

def actualOver : first (source K R u s) ≃ₜ Pair.pointSpace (Schemes.fiber (pr₂ (proj K R) u) s) :=
  ((pulls K R u).point s).symm.trans (fiberHomeo _ _).symm

theorem over_image (z : Chain (first (source K R u s)) k) (h : IsCycle ∅ k z) :
    Represents (range (along (fiberMap (pr₂ (proj K R) u) s (pullMap (proj K R) u (mark R))))) k
      (mapping (asMap (actualOver K R u s)) k z)
      (overClasses K R u k s ((source K R u s).project k (lift _ k z h))) := by
  let D := source K R u s
  have he := (resolves D k).represents (lift D k z h)
  rw [projectValue,show (lift D k z h).val k (0 : Fin 1) = z from put_value D k z] at he
  have hh := (he.map ((pulls K R u).iso s).inv).map (pointIso (pr₂ (proj K R) u) (pullMap (proj K R) u (mark R)) s).inv
  rw [← mapping_comp] at hh
  exact hh

variable {s} {t : Point T} [IsClosedImmersion t.left]

theorem over_travels (γ : Path s t) (v : (source K R u s).H k) (w : (source K R u t).H k) :
    (bundle K R).Travels (γ.map (character_continuous K u)) k v w ↔
    Schemes.Travels (pr₂ (proj K R) u) (pullMap (proj K R) u (mark R)) k γ
      (overClasses K R u k s v) (overClasses K R u k t w) := by
  refine (ordinary_travels _ k v w).trans ?_
  unfold Schemes.Travels
  rw [(pulls K R u).travels,over_identified,over_identified]

end SharpPeriods.Hyperdescent.Single
