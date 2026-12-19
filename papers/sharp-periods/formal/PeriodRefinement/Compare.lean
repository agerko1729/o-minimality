module

public import PeriodRefinement.Periods
public import PeriodFormalSmooth.SmoothPeriod

@[expose] public section

/-! # Naturality of smooth ambient comparison -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open scoped Classical
namespace SharpPeriods.FormalSmooth

variable {K : Type} [CommRing K] {m k : ℕ} {A B C D : Covering m K}
    [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (C.ring i)]
    (p : Hom C A) (h : p.Closed)

def lift : Hom (generators A).ambient C :=
  (generators C).π.comp ((generators C).back (generators A) p h)

theorem lift_eq : p.comp (lift p h) = (generators A).π := by
  rw [lift,← Hom.assoc,Generators.back_eq]

variable [Algebra ℂ K] [∀ i, Algebra ℂ (C.ring i)] [∀ i, IsScalarTower ℂ K (C.ring i)]
    [∀ i, Algebra.FormallySmooth K (C.ring i)]

theorem lifted (z : Homotopy.Cohomology A k) :
    (lift p h).induced k z = (identify p h k).symm z := by
  rw [lift,Hom.comp_induced]
  rfl

variable [∀ i, Algebra.FiniteType K (B.ring i)] [∀ i, Algebra.FiniteType K (D.ring i)]
    [∀ i, Algebra ℂ (D.ring i)] [∀ i, IsScalarTower ℂ K (D.ring i)]
    [∀ i, Algebra.FormallySmooth K (D.ring i)]
    (q : Hom D B) (g : q.Closed) (f : Hom A B) (u : Hom C D)
    (e : (q.comp u).Agrees (f.comp p))

include e in
theorem natural (z : C.cochains.Cohomology k) :
    identify q g k (u.induced k z) = Homotopy.functor f k (identify p h k z) := by
  let v := (generators A).lifted (generators B) f
  have ha : (u.comp (lift p h)).Agrees ((lift q g).comp v) := by
    apply Hom.agree_left g
    dsimp only [v]
    rw [← Hom.assoc,← Hom.assoc,lift_eq,Generators.realizes,← lift_eq p h]
    exact fun i x => e i ((lift p h).map i x)
  have hd := Homotopy.agree (generators A) _ _ ha k
  rw [Hom.comp_induced,Hom.comp_induced] at hd
  have he := DFunLike.congr_fun hd (identify p h k z)
  simp only [LinearMap.comp_apply,lifted,LinearEquiv.symm_apply_apply] at he
  rw [he,LinearEquiv.apply_symm_apply]
  rfl

end SharpPeriods.FormalSmooth


end

/-! # Intrinsic refinement on a diagram of singular algebras -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open scoped Classical
namespace SharpPeriods.Refinement

variable {m l k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {A C : Covering l K} {B D : Covering m K}
    (f : Fin m → Fin l)

instance shiftedSmooth [∀ i, Algebra.FormallySmooth K (A.ring i)] :
    ∀ i, Algebra.FormallySmooth K ((shift A f).ring i) :=
  fun i => inferInstanceAs <| Algebra.FormallySmooth K (A.ring (Change.target f i))

instance polynomialSmooth (P : Generators A) : ∀ i, Algebra.FormallySmooth K (P.ambient.ring i) :=
  fun _ => inferInstance

variable [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]
    (b : Hom (shift A f) B)

noncomputable def intrinsic (k : ℕ) : Homotopy.Cohomology A k →ₗ[K] Homotopy.Cohomology B k :=
  (Homotopy.functor b k).comp ((FormalSmooth.identify (shiftMap f (generators A).π) (shift_closed f _ (generators A).closed) k).toLinearMap.comp
    (induced (generators A).ambient f k))

theorem intrinsic_projects (z : Homotopy.Cohomology A k) :
    (generators B).π.induced k (intrinsic f b k z) = pull f k b ((generators A).π.induced k z) := by
  unfold intrinsic
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← LinearMap.comp_apply,Homotopy.functor,Generators.natural]
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,FormalSmooth.projects,induced_shift]
  rfl

variable [∀ i, Algebra.FiniteType K (C.ring i)] [∀ i, Algebra.FiniteType K (D.ring i)]
    [∀ i, Algebra ℂ (C.ring i)] [∀ i, IsScalarTower ℂ K (C.ring i)]
    [∀ i, Algebra ℂ (D.ring i)] [∀ i, IsScalarTower ℂ K (D.ring i)]
    [∀ i, Algebra.FormallySmooth K (C.ring i)] [∀ i, Algebra.FormallySmooth K (D.ring i)]
    (p : Hom C A) (hp : p.Closed) (q : Hom D B) (hq : q.Closed)
    (u : Hom (shift C f) D) (he : (q.comp u).Agrees (b.comp (shiftMap f p)))

include he in
theorem intrinsic_compares (z : C.cochains.Cohomology k) :
    FormalSmooth.identify q hq k (pull f k u z) = intrinsic f b k (FormalSmooth.identify p hp k z) := by
  let P := generators A
  let g := FormalSmooth.lift p hp
  have hc : (q.comp (u.comp (shiftMap f g))).Agrees (b.comp (shiftMap f P.π)) := by
    rw [show P.π = p.comp g from (FormalSmooth.lift_eq p hp).symm]
    exact fun i x => he i (g.map (Change.target f i) x)
  have hh := FormalSmooth.natural (shiftMap f P.π) (shift_closed f _ P.closed) q hq b _ hc
    (induced P.ambient f k (FormalSmooth.identify p hp k z))
  rw [Hom.comp_induced,LinearMap.comp_apply,induced_shift,show g = FormalSmooth.lift p hp from rfl,FormalSmooth.lifted,
    LinearEquiv.symm_apply_apply] at hh
  exact hh

include he hp hq in
theorem intrinsic_bijective (hu : Function.Bijective (pull f k u)) :
    Function.Bijective (intrinsic f b k) := by
  let E := FormalSmooth.identify p hp k
  have hh : intrinsic f b k = ((FormalSmooth.identify q hq k).toLinearMap.comp (pull f k u)).comp E.symm.toLinearMap := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨x,rfl⟩ := E.surjective z
    change intrinsic f b k (E x) = FormalSmooth.identify q hq k ((pull f k u) (E.symm (E x)))
    rw [E.symm_apply_apply]
    exact (intrinsic_compares f b p hp q hq u he x).symm
  rw [hh]
  exact ((FormalSmooth.identify q hq k).bijective.comp hu).comp E.symm.bijective

end SharpPeriods.Refinement


end

/-! # Invariance of intrinsic periods under refinement -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Cycles.Chains
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings SharpPeriods.AffineRings
open scoped Classical
namespace SharpPeriods.Refinement

variable {m l k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K]
    {A : Covering l K} {B : Covering m K} (f : Fin m → Fin l)

variable [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)]
    (b : Hom (shift A f) B) {S : Affine K} {R : Frames A} {Q : Frames B}
    {X : Type} [TopologicalSpace X] {D : Transport.Bundle S.Ambient X}
    {U : Set S.Ambient} {F : Family D U l} {G : Family D U m}
    (P : A.Atlas (layout A S R) F) (W : B.Atlas (layout B S Q) G)

variable [Nontrivial K] [Algebra.FiniteType ℂ K]
    [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]
    {f b P W} (h : Matches f b P W)

include h in
theorem Matches.intrinsic_same (z : Homotopy.Cohomology A k) :
    Homotopy.pairing W (intrinsic f b k z) = Homotopy.pairing P z := by
  rw [← Homotopy.restriction,← Homotopy.restriction,intrinsic_projects,h.same]

end SharpPeriods.Refinement
