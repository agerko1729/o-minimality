module

public import PeriodCovariant.Comparison
public import PeriodCovariant.Germ
public import PeriodLocalPeriods.Value
public import PeriodFormalConnection

@[expose] public section

/-! # Transporting a finite subsystem between affine covers -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant

open Concrete Schemes CategoryTheory AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    (A : Regions C f) (p : X ⟶ Schemes.affine K)
    (E : Layout (A.covering p).cochains) (k : ℕ)
variable {n : ℕ} {C' : Cover X n} (A' : Regions C' f)
    (E' : Layout (A'.covering p).cochains)

structure Isomorphism where
  map : A.Cohomology p k ≃ₗ[K] A'.Cohomology p k
  commutes : ∀ τ z, (FormalConnection.gauss (A'.covering p) k).apply τ (map z) =
    map ((FormalConnection.gauss (A.covering p) k).apply τ z)
  integrals : ∀ z x, A'.period p E' (map z) x = A.period p E z x

namespace Isomorphism

variable {A p E k A' E'} (g : Isomorphism A p E k A' E') (T : Subsystem A p k)

def image : Subsystem A' p k where
  carrier := T.carrier.map g.map.toLinearMap
  finite := T.finite.map _
  stable τ := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,T.stable τ hz,(g.commutes τ z).symm⟩

def change : T.carrier ≃ₗ[K] (g.image T).carrier := g.map.submoduleMap T.carrier

theorem change_action (τ : Derivation ℂ K K) (z : T.carrier) :
    (g.image T).action τ (g.change T z) = g.change T (T.action τ z) :=
  Subtype.ext (g.commutes τ z.val)

theorem change_value (s : Concrete.base K) (c : betti p f s k) (z : T.carrier) :
    (g.image T).restrict E' s c (g.change T z) = T.restrict E s c z :=
  DFunLike.congr_fun (g.integrals z.val s) c

end Isomorphism

end SharpPeriods.Variation.Covariant


end

/-! ## Covariance of horizontal continuation under a change of affine cover -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant

open Concrete Schemes CategoryTheory AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    (A : Regions C f) (p : X ⟶ Schemes.affine K)
    (E : Layout (A.covering p).cochains) (k : ℕ)
variable {n : ℕ} {C' : Cover X n} (A' : Regions C' f)
    (E' : Layout (A'.covering p).cochains)

namespace Isomorphism

variable {A p E k A' E'} (g : Isomorphism A p E k A' E') (T : Subsystem A p k)
    {u v : Concrete.base K} (γ : Path u v) (V : unitInterval → (g.image T).carrier → ℂ)

def pull (i : unitInterval) (z : T.carrier) := V i (g.change T z)

theorem change_inverse (τ : Derivation ℂ K K) (z : (g.image T).carrier) :
    T.action τ ((g.change T).symm z) = (g.change T).symm ((g.image T).action τ z) := by
  apply (g.change T).injective
  rw [← g.change_action,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

/-- The horizontal-germ condition itself is invariant. It is
unnecessary to specify an initial cycle to change covers. -/
theorem continuation_iff : (g.image T).Along γ V ↔ T.Along γ (g.pull T V) := by
  constructor
  · intro hv i
    obtain ⟨W,P,N,hP,F,hF,h⟩ := hv i
    refine ⟨W,P,N,hP,fun x => (F x).comp (g.change T).toLinearMap,fun z => ?_,?_⟩
    · change N.Fits (fun x => F x (g.change T z)) (fun τ x => F x (g.change T (T.action τ z)))
      simp_rw [← g.change_action]
      exact hF _
    filter_upwards [h] with j hj
    exact ⟨hj.1,funext fun z => congrFun hj.2 (g.change T z)⟩
  intro hv i
  obtain ⟨W,P,N,hP,F,hF,h⟩ := hv i
  refine ⟨W,P,N,hP,fun x => (F x).comp (g.change T).symm.toLinearMap,fun z => ?_,?_⟩
  · change N.Fits (fun x => F x ((g.change T).symm z))
      (fun τ x => F x ((g.change T).symm ((g.image T).action τ z)))
    simp_rw [← g.change_inverse]
    exact hF _
  filter_upwards [h] with j hj
  refine ⟨hj.1,funext fun z => ?_⟩
  exact (congrFun hj.2 ((g.change T).symm z)).trans (congrArg (V j) ((g.change T).apply_symm_apply z))

theorem same_germ (z : A.Cohomology p k) (x : Concrete.base K) (a b : betti p f x k) :
    SameGerm A' p E' k (g.map z) x a b ↔ SameGerm A p E k z x a b := by
  unfold SameGerm
  simp only [g.integrals]

end Isomorphism


end SharpPeriods.Variation.Covariant


end

/-! ## The canonical isomorphism for unrelated presentations -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant

open Concrete Schemes CategoryTheory AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    (A : Regions C f) (p : X ⟶ Schemes.affine K)
    (E : Layout (A.covering p).cochains) (k : ℕ)
variable {n : ℕ} {C' : Cover X n} (A' : Regions C' f)
    (E' : Layout (A'.covering p).cochains)

variable [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]

attribute [local irreducible] CoverIndependence.compare Schemes.Regions.covering FormalConnection.gauss

set_option maxHeartbeats 1200000 in
/-- The affine-cover comparison on the scheme gives exactly
an isomorphism of period systems, even for unrelated base
coordinates. -/
def canonical : Isomorphism A p E k A' E' := by
  let _ := Schemes.locallyFinite p
  let _ := Schemes.separated p
  exact ⟨CoverIndependence.compare A A' p k,fun τ z => FormalConnection.independent A A' p k τ z,
    fun z s => LocalPeriods.same p f A A' z E E' s⟩


end SharpPeriods.Variation.Covariant
