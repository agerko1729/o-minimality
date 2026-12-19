module

public import PeriodCoverIndependence.Indices
public import PeriodAffineDescent
public import PeriodCoverIndependence.Maps

@[expose] public section

/-! # Composition on embedding-independent cohomology -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open scoped Classical
namespace SharpPeriods.Refinement

variable {K : Type} [CommRing K] [Algebra ℂ K] {l m n k : ℕ}
    {A : Covering l K} {B : Covering m K} {C : Covering n K}
    (f : Fin m → Fin l) (g : Fin n → Fin m) (b : Hom (shift A f) B) (c : Hom (shift B g) C)
    [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]
    [∀ i, Algebra.FiniteType K (C.ring i)]

def composed : Hom (shift A (f ∘ g)) C := c.comp ((shiftMap g b).comp (two A f g))

theorem intrinsic_comp (z : Homotopy.Cohomology A k) :
    intrinsic (f ∘ g) (composed f g b c) k z = intrinsic g c k (intrinsic f b k z) := by
  rw [AffineDescent.factorization (f ∘ g),AffineDescent.factorization g c,AffineDescent.factorization f b]
  simp only [LinearMap.comp_apply,composed,action_comp]
  rw [restriction_natural,← intrinsic_two f g,AffineDescent.factorization,LinearMap.comp_apply]

end SharpPeriods.Refinement


end

/-! # Composition of refinement maps for the actual scheme intersections -/

noncomputable section
set_option autoImplicit false
open Set Function CategoryTheory SharpPeriods.Schemes SharpPeriods.Embeddings
open SharpPeriods.Cech (Index setAt)
open SharpPeriods.Cech.Change (target)
open scoped Classical
namespace SharpPeriods.CoverIndependence.Refines

variable {X Y : Space} {l m n : ℕ} {C : Cover X l} {D : Cover X m} {E : Cover X n}
    {a : Fin m → Fin l} {t : Fin n → Fin m} {b : Y ⟶ X}
    (h : Refines a C D) (e : Refines t D E)
    (T : Regions C b) (V : Regions D b) (Z : Regions E b)
    {K : Type} [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K) (k : ℕ)

theorem self (C : Cover X l) : Refines id C C := fun _ => Subset.rfl

include h e in
theorem trans : Refines (a ∘ t) C E := fun i => (e i).trans (h _)

theorem hom_one : (self C).hom T T p = Refinement.one (T.covering p) := by
  refine Hom.ext (funext fun i => ?_)
  have he : (self C).map T T i = T.restriction _ _ (Refinement.one_le i) := by
    apply spec_inj
    rw [map,Regions.restriction,spec_recover,spec_recover]
    exact T.inject _ ((fac _ _ _ _).trans (T.arrow_fac ..).symm)
  exact AlgHom.ext fun z => DFunLike.congr_fun he z

theorem identity (x : Homotopy.Cohomology (T.covering p) k) : (self C).act T T p k x = x := by
  rw [act,hom_one,Refinement.intrinsic_one]

theorem hom_trans : (h.trans e).hom T Z p =
    Refinement.composed a t (h.hom T V p) (e.hom V Z p) := by
  refine Hom.ext (funext fun i => ?_)
  have he : (h.trans e).map T Z i = (e.map V Z i).comp
      ((h.map T V (target t i)).comp (T.restriction _ _ (Refinement.two_le a t i))) := by
    apply spec_inj
    simp only [spec_comp,map,Regions.restriction,spec_recover]
    apply T.inject
    rw [fac,Category.assoc,Category.assoc,T.arrow_fac,fac,fac]
  exact AlgHom.ext fun z => DFunLike.congr_fun he z

theorem comp (x : Homotopy.Cohomology (T.covering p) k) :
    (h.trans e).act T Z p k x = e.act V Z p k (h.act T V p k x) := by
  rw [act,hom_trans h e T V Z p,Refinement.intrinsic_comp]
  rfl

theorem congr {a' : Fin m → Fin l} (h' : Refines a' C D) (he : a = a') :
    h.act T V p k = h'.act T V p k := by subst a';rfl

end SharpPeriods.CoverIndependence.Refines
