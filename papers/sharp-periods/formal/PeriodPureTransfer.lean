module

public import PeriodPureTransfer.Polarization

@[expose] public section

/-! # Opposition and polarizations from the scheme fiber to its intrinsic singular lattice -/

noncomputable section

open Set Function
open scoped Classical ComplexOrder
namespace SharpPeriods.PureTransfer
open RationalHodge FiniteHodge PureDegeneration Hodge.Decomposition
variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (h : Hodge.Full L)

variable {W : Type} [AddCommGroup W] [Module ℂ W] {M : Set W} (g : Hodge.Full M)
  (e : V ≃ₗ[ℂ] W) (p : ∀x,x∈L ↔ e x∈M)

include p in
theorem bar (U : Submodule ℂ V) :
    (U.comap (conjugate h)).map e.toLinearMap = (U.map e.toLinearMap).comap (conjugate g) := by
  apply Submodule.ext
  intro x
  obtain ⟨u,rfl⟩ := e.surjective x
  rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply,Submodule.mem_comap,Submodule.mem_comap,
    compatible h g e p,Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]

include p in
theorem opposed {k : ℕ} {F : ℤ → Submodule ℂ V} (a : Opposed h k F) :
    Opposed g k (fun j => (F j).map e.toLinearMap) := by
  intro j
  rw [←bar h g e p]
  exact (a j).map (Submodule.orderIsoMapComap e)

end SharpPeriods.PureTransfer
end

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureTransfer
open AlgebraicBundleCech PureForms PureCech Schemes CoverIndependence LocalPeriods
open PureFibers
open PureDegeneration
attribute [local instance] PureFibers.smooth PureFibers.compact joint_smooth joint_mono
variable {B : Space} [Smooth B.hom] (P : GeometricPeriods.Pair B) (x : Point B)
  [Smooth P.p.left] [IsSeparated P.p.left]

abbrev sourceFlag := canonical (pr₂ P.p x) (pullMap P.p x P.i) P.degree
abbrev sourceFull := PureAtlas.full (pr₂ P.p x) (pullMap P.p x P.i) P.degree

theorem pure (s : Strict P.p P.i x)
    (a : Nonempty (Polarized (sourceFull P x) P.degree (sourceFlag P x))) : Conclusion P x := by
  apply conclusion P x s
  exact ⟨push (sourceFull P x) (P.lattice.full x) (moveFiber P.p P.i x P.degree)
    (integral P.p P.i P.degree x) a.some⟩

theorem real (a : Opposed (sourceFull P x) P.degree (sourceFlag P x)) :
    ∀ j,IsCompl (geometric P x j) ((geometric P x ((P.degree:ℤ)+1-j)).comap (MixedStrictness.starV P x)) :=
  opposed (sourceFull P x) (P.lattice.full x) (moveFiber P.p P.i x P.degree)
    (integral P.p P.i P.degree x) a

structure Claims : Prop where
  integral : ∀{S X Y : Space} (p : X ⟶ S) (b : Y ⟶ X) (k : ℕ) [LocallyOfFiniteType S.hom] (x : Point S)
    (v : Dual (b:=pullMap p x b) (pr₂ p x) k idPoint),
    v∈PureAtlas.integral (pr₂ p x) (pullMap p x b) k ↔ moveFiber p b x k v∈lattice p b x k
  geometric : ∀{B : Space} [Smooth B.hom] (P : GeometricPeriods.Pair B) (x : Point B)
    [Smooth P.p.left] [IsSeparated P.p.left],
    (Opposed (sourceFull P x) P.degree (sourceFlag P x) →
      ∀j,IsCompl (geometric P x j) ((geometric P x ((P.degree:ℤ)+1-j)).comap (MixedStrictness.starV P x))) ∧
    (Strict P.p P.i x → Nonempty (Polarized (sourceFull P x) P.degree (sourceFlag P x)) → Conclusion P x)

theorem verified : Claims where
  integral := integral
  geometric P x _ _ := ⟨real P x,pure P x⟩

end SharpPeriods.PureTransfer
