module

public import PeriodMixedFlags.Preimage

@[expose] public section

/-!
# Construction of a graded-polarized filtered left period module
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

structure Conditions : Prop where
  rising : ∀ i : Fin l,W i.castSucc ≤ W i.succ
  parallel : ∀ i,Hodge.Parallel P.germs (fun x v => v ∈ W i x)
  filtered : HodgeFlags.Variation A G

abbrev bifiltered (Y : FilteredLeft A.L n) : Bifiltered A.image.F n := Y.algebraic
abbrev Polarized (Y : FilteredLeft A.L n) := Hodge.Decomposition.Graded A.image.identify (bifiltered A Y)

def Realizable (T : (betti W G a).Polarization n) :=
  ∃ (Y : FilteredLeft A.L n) (t : Polarized A Y),Y.shift = a ∧ data t = ⟨betti W G a,T⟩

variable {W G a} (T : (betti W G a).Polarization n) (r : ∀ i,HodgeWeights.Rational (W i))
include r

theorem assembly (c : Conditions W G A) : Realizable W G a A T := by
  let D := A.image
  choose V hV eV using fun i => (HodgeWeights.correspondence A (W i) (r i)).mp (c.parallel i)
  obtain ⟨F,hF⟩ := (HodgeFlags.variation A G).mp c.filtered
  have s (i) : HodgeFlags.Step D (W i) := (HodgeFlags.criterion D _).mpr ⟨V i,hV i⟩
  have q (i : Fin l) (j : ℕ) := quotient_parts T c.rising (antitone_int_of_succ_le c.filtered.decreasing)
    D s c.filtered.step i (a i+j)
  choose H hH using fun i j => (HodgeFlags.criterion D _).mp (q i j).1
  have eq (i : Fin l) (j : ℕ) (U : Op S) :
      (H i j).sections U = (V i.castSucc).sections U ⊔ ((V i.succ).sections U ⊓ (F (a i+j)).sections U) := by
    have ev (k) : (V k).sections U = sections D (W k) U.val := HodgeWeights.sections _ _ (hV k) U.val
    have ef (p) : (F p).sections U = sections D (G p) U.val := HodgeWeights.sections _ _ (hF.realizes p) U.val
    have eh : (H i j).sections U = sections D (preimage W G i (a i+j)) U.val :=
      HodgeWeights.sections _ _ (hH i j) U.val
    rw [ev,ev,ef,eh]
    exact (q i j).2 U
  let Y : FilteredLeft A.L n := ⟨V,F,H,a,fun i j _ => eq i j,
    fun i => (HodgeWeights.inclusions D _ (hV _) (hV _)).mpr (c.rising i),hF.decreasing,eV,hF.respects⟩
  have e : betti W G a = flags (bifiltered A Y) := by
    apply Flags.eq
    · exact funext fun x => funext fun i => (hV i x).symm
    · exact funext fun x => funext fun p => (hF.realizes p x).symm
    · exact funext fun x => funext fun i => funext fun j => (hH i j x).symm
  refine ⟨Y,(expose _).symm (MixedComparison.shift e T),rfl,?_⟩
  exact shift_eq e T

end SharpPeriods.MixedFlags
