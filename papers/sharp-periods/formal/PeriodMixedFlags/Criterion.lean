module

public import PeriodMixedFlags.Assembly

@[expose] public section

/-!
# A necessary and sufficient criterion for a prescribed mixed period realization
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedFlags

open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison MixedComparison
open HodgeWeights (Flag Realizes)
open MixedStrictness (level level_le)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {n : Fin l → ℕ}
  (W : Fin (l+1) → Flag P) (G : ℤ → Flag P) (a : Fin l → ℤ)
variable {d : ℤ} (A : PerversePeriods.Realization P d)

variable {W G a} (T : (betti W G a).Polarization n) (r : ∀ i,HodgeWeights.Rational (W i))
include r

theorem criterion : Conditions W G A ↔ Realizable W G a A T := by
  refine ⟨assembly A T r,?_⟩
  rintro ⟨Y,t,_,e⟩
  have eq : flags (bifiltered A Y) = betti W G a := congrArg Sigma.fst e
  have v (i) : Realizes A.image (W i) (Y.W i) := fun x => congrArg (fun u => u.W x i) eq
  have f (p) : Realizes A.image (G p) (Y.G p) := fun x => congrArg (fun u => u.G x p) eq
  exact ⟨fun i => (HodgeWeights.inclusions A.image _ (v _) (v _)).mp (Y.increases i),
    fun i => (HodgeWeights.correspondence A _ (r i)).mpr ⟨Y.W i,v i,Y.submodule i⟩,
    (HodgeFlags.variation A G).mpr ⟨Y.G,f,Y.decreases,Y.compatible⟩⟩

theorem invariant (B : PerversePeriods.Realization P d) :
    Realizable W G a A T ↔ Realizable W G a B T := by
  rw [← criterion A T r,← criterion B T r]
  have e := HodgeFlags.independent A G B
  exact ⟨fun c => ⟨c.rising,c.parallel,e.mp c.filtered⟩,fun c => ⟨c.rising,c.parallel,e.mpr c.filtered⟩⟩

theorem all_realizations :
    Conditions W G A ↔ ∀ B : PerversePeriods.Realization P d,Realizable W G a B T :=
  ⟨fun c B => (invariant A T r B).mp (assembly A T r c),fun e => (criterion A T r).mpr (e A)⟩

end SharpPeriods.MixedFlags
