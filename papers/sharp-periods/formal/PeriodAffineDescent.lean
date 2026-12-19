module

public import PeriodAffineDescent.Trivializations
public import PeriodAffineDescent.Singular

@[expose] public section

/-! # Clearing the denominators of a local inverse -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.Subcover
namespace SharpPeriods.AffineDescent

variable {K R T : Type} [CommRing K] [CommRing R] [CommRing T] [Algebra K R] [Algebra K T]

theorem near_of_inverse (f : R →ₐ[K] T) (x : R) (g : T →+* Loc x)
    (j : Loc x →+* Loc (f x)) (hg : ∀ a, g (f a) = put K x a)
    (hj : ∀ a, j (put K x a) = put K (f x) (f a))
    (he : ∀ b, j (g b) = put K (f x) b) : Near f x ⊥ ⊥ := by
  constructor
  · intro b
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj x (g b)
    change g b * put K x x ^ n = put K x a at ha
    have hx := congrArg j ha
    rw [map_mul,map_pow,he,hj,hj,← map_pow,← map_mul,mul_comm b] at hx
    obtain ⟨m,hm⟩ := IsLocalization.Away.exists_of_eq (f x)
      (show algebraMap T (Loc (f x)) (f x ^ n * b) = algebraMap _ _ (f a) from hx)
    exact ⟨m+n,x^m*a,by rw [pow_add,mul_assoc,map_mul,map_pow,hm]⟩
  intro a ha
  have hz : f a = 0 := ha
  have hx : put K x a = put K x 0 := by rw [← hg,hz,map_zero,map_zero]
  obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq x
    (show algebraMap R (Loc x) a = algebraMap _ _ 0 from hx)
  exact ⟨n,hn.trans (mul_zero _)⟩

end SharpPeriods.AffineDescent


end

/-! # Invariance of intrinsic classes and periods under an affine subcover -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Leray SharpPeriods.Refinement SharpPeriods.AffineRings
namespace SharpPeriods.AffineDescent

variable {m l k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K]
    {A : Covering l K} {B : Covering m K} (f : Fin m → Fin l) (b : Hom (shift A f) B)
    [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]

theorem factorization (k : ℕ) : intrinsic f b k = (Homotopy.functor b k).comp (Subcover.restrict A f k) := by
  have he : Homotopy.functor (Hom.id (shift A f)) k = LinearMap.id := (generators _).action_id
  unfold Subcover.restrict intrinsic
  rw [he,LinearMap.id_comp]

theorem bijective (hf : Injective f) (h : LocalCover A f) (hb : b.Closed) (k : ℕ) :
    Bijective (intrinsic f b k) := by
  rw [factorization f b k]
  have he : Bijective (Homotopy.functor b k) := ((generators (shift A f)).equivalence (generators B) b hb k).bijective
  exact he.comp (singular f hf h k)

variable [Algebra.FiniteType ℂ K] [Nontrivial K]
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)]
    {S : Affine K} {R : Frames A} {Q : Frames B}
    {X : Type} [TopologicalSpace X] {D : Cycles.Transport.Bundle S.Ambient X}
    {U : Set S.Ambient} {F : Family D U l} {G : Family D U m}
    {P : A.Atlas (layout A S R) F} {W : B.Atlas (layout B S Q) G}

theorem verified (hf : Injective f) (h : LocalCover A f) (hb : b.Closed) (e : Matches f b P W) :
    ∃ g : Homotopy.Cohomology A k ≃ₗ[K] Homotopy.Cohomology B k,
      g.toLinearMap = intrinsic f b k ∧ ∀ z, Homotopy.pairing W (g z) = Homotopy.pairing P z :=
  ⟨LinearEquiv.ofBijective _ (bijective f b hf h hb k),rfl,e.intrinsic_same⟩

end SharpPeriods.AffineDescent
