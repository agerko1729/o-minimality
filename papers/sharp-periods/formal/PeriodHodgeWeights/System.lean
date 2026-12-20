module

public import PeriodHodgeWeights.Correspondence

@[expose] public section

/-!
# Algebraization of a full rational weight filtration
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeWeights

open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison PerversePeriods
variable {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} {d : ℤ}
  (A : Realization P d) (B : Realization Q d) (W : Flag P)

variable {l : ℕ} {depth : Fin l → ℕ} (z : MixedComparison.Data P depth)

def Algebraic (Y : Fin (l+1) → Part A.M) : Prop :=
  (∀ i, Realizes A.image (fun x => z.1.W x i) (Y i) ∧ HodgeBundles.Preserves A.L (Y i)) ∧
  (∀ i : Fin l,Y i.castSucc ≤ Y i.succ)

theorem system (r : ∀ i,Rational (fun x => z.1.W x i)) :
    RationalHodge.Weights z ↔ ∃ Y,Algebraic A z Y := by
  constructor
  · intro h
    choose Y hy he using fun i => (correspondence A _ (r i)).mp (h.parallel i)
    exact ⟨Y,fun i => ⟨hy i,he i⟩,fun i => (inclusions A.image _ (hy _) (hy _)).mpr (fun x => h.le x i)⟩
  rintro ⟨Y,hy,he⟩
  exact ⟨fun x i => (inclusions A.image _ (hy _).1 (hy _).1).mp (he i) x,
    fun i => (correspondence A _ (r i)).mpr ⟨Y i,hy i⟩⟩

theorem graded (h : RationalHodge.Weights z) (r : RationalHodge.RationalData z) :
    (∃ Y,Algebraic A z Y) ∧ ∀ x i, Hodge.Full (RationalHodge.Z z x i) :=
  ⟨(system A z (fun i x => r.rational x i)).mp h,RationalHodge.full h r⟩

end SharpPeriods.HodgeWeights
