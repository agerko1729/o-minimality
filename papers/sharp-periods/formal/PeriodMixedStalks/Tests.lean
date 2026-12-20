module

public import PeriodMixedStalks.Local

@[expose] public section

/-!
# Testing a finite intersection of direct summands over a local ring
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open scoped Pointwise
variable {R V W : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Projection along a split submodule. -/
structure Test (I : Submodule R V) where
  p : V →ₗ[R] V
  kill : I ≤ p.ker
  diff : ∀ v, v - p v ∈ I

def retract (f : W →ₗ[R] V) (g : V →ₗ[R] W) (h : LeftInverse g f) : Test f.range where
  p := LinearMap.id - f.comp g
  kill := by
    rintro _ ⟨a,rfl⟩
    change f a - f (g (f a)) = 0
    rw [h,sub_self]
  diff v := by
    change v - (v - f (g v)) ∈ f.range
    rw [sub_sub_cancel]
    exact ⟨g v,rfl⟩

theorem free_test (I : Submodule R V) [Module.Free R (V ⧸ I)] : Nonempty (Test I) := by
  obtain ⟨g,hg⟩ := I.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr I.mkQ_surjective)
  refine ⟨g.comp I.mkQ,fun v hv => ?_,fun v => ?_⟩
  · change g (I.mkQ v) = 0
    rw [show I.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hv,map_zero]
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change I.mkQ (v - g (I.mkQ v)) = 0
  rw [map_sub,show I.mkQ (g (I.mkQ v)) = I.mkQ v from LinearMap.congr_fun hg _,sub_self]

variable [IsLocalRing R] [Module.Finite R V] [Module.Free R V] {ι : Type} [Fintype ι]
  (P : Submodule R V) (Z : ι → Submodule R V)

/-- Every class in the intersection of the reduced subspaces lifts
from the proposed image. Then the full intersection is that image. -/
theorem intersect_free (T : ∀ i, Test (Z i)) (hp : ∀ i, P ≤ Z i)
    (h : ∀ v, (∀ i, ∃ w ∈ Z i, v-w ∈ radical R V) → ∃ u ∈ P, v-u ∈ radical R V) :
    P = (⨅ i,Z i) ∧ Module.Free R P ∧ Module.Free R (V ⧸ P) := by
  let e := LinearMap.pi (fun i => (T i).p)
  have he : e.ker = ⨅ i,Z i := by
    ext v
    rw [Submodule.mem_iInf]
    constructor
    · intro hv i
      have hz : (T i).p v = 0 := congrFun hv i
      simpa only [hz,sub_zero] using (T i).diff v
    · intro hv
      exact funext fun i => (T i).kill (hv i)
  have hP : P ≤ e.ker := he.symm ▸ le_iInf hp
  have ha : ∀ v, e v ∈ radical R (ι → V) → ∃ u ∈ P, v-u ∈ radical R V := by
    intro v hv
    refine h v (fun i => ⟨v-(T i).p v,(T i).diff v,?_⟩)
    rw [sub_sub_cancel]
    exact sends (LinearMap.proj i : (ι → V) →ₗ[R] V) hv
  obtain ⟨eq,t,ht⟩ := lift_exact e P hP ha
  have hh : t.comp (P.liftQ e hP) = LinearMap.id := by
    refine LinearMap.ext fun a => ?_
    obtain ⟨b,rfl⟩ := P.mkQ_surjective a
    exact LinearMap.congr_fun ht b
  let _ := Module.Projective.of_split (P.liftQ e hP) t hh
  have _ : Module.Free R (V ⧸ P) := Module.free_of_flat_of_isLocalRing
  obtain ⟨q⟩ := free_test P
  let r := (LinearMap.id-q.p).codRestrict P q.diff
  have hr : r.comp P.subtype = LinearMap.id := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    exact sub_eq_self.mpr (q.kill v.property)
  let _ := Module.Projective.of_split P.subtype r hr
  let _ := Module.Finite.of_surjective r (fun v => ⟨v.1,LinearMap.congr_fun hr v⟩)
  exact ⟨eq.trans he,Module.free_of_flat_of_isLocalRing,inferInstance⟩

end SharpPeriods.MixedStalks
