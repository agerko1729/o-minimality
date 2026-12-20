module

public import PeriodSaitoPolarizations.Recover

@[expose] public section

/-!
# All effective weight intervals have the same polarization criterion
-/

noncomputable section

namespace SharpPeriods.SaitoPolarizations

open Set Function Filter CategoryTheory AlgebraicGeometry GeometricPeriods
open Schemes (Space Point)
open DeligneStrata (Structure W F)
open DeligneSystems (slot index weights flags depth Span Layers At lo hi Flat Identifies Realized Admissible travel space lattice)
open DeligneDescentFlags (joint)
open DeligneMorphism (Parallel)
open RationalHodge (Agrees)
open DeligneEffective (Effective)
open MixedComparison (V)
open scoped Classical Topology Schemes
set_option autoImplicit false
variable {S : Space} [Smooth S.hom] {P : Pair S} {M : Structure P} {d l : ℕ} {x y : Point S}

open DeligneGradedMap (Grade)
open FiniteHodge (Bil)
variable (v : Ordinary M) {a b : ℤ} {n : ℕ}

theorem zero (k : ℕ) (s : ∀x,(M x).W k=(M x).W ((k:ℤ)-1)) : Ready v (k-1) k k := by
  let C x := (DeligneLayers.construct (M x) (v.effective x) k (DeligneGradedPolarization.unchanged _ k (s x))).some
  refine ⟨C,fun x y γ t u => ?_⟩
  have w : t=0 := by
    obtain ⟨a,rfl⟩ := (RationalHodge.low _ _).mkQ_surjective t
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change a.val∈(M x).W ((k:ℤ)-1)
    rw [←s x];exact a.prop
  rw [w,map_zero,map_zero,map_zero]
  rfl

theorem grades_iff (s : Span M d l) : Grades (d:=d) (l:=l) v ↔ All v := by
  constructor
  · intro t k
    by_cases e : k<d
    · apply zero v
      intro x
      exact le_antisymm (((M x).up (show (k:ℤ) ≤ index d 0-1 by unfold index;omega)).trans ((s.1 x).le.trans bot_le))
        ((M x).up (by omega))
    by_cases w : d+l≤k
    · apply zero v
      intro x
      exact le_antisymm (le_top.trans ((s.2 x).ge.trans ((M x).up (by unfold index;omega)))) ((M x).up (by omega))
    let j : Fin l := ⟨k-d,by omega⟩
    have h := t j
    rwa [DeligneGradedImage.low,DeligneGradedImage.high,show depth d l j=k by dsimp [depth,j];omega] at h
  intro h j
  rw [DeligneGradedImage.low,DeligneGradedImage.high]
  exact h _

theorem columns (s : Realized M d l) : All v :=
  (grades_iff v (reads s).2).mp (recover v s)


end SharpPeriods.SaitoPolarizations
