module

public import PeriodHodgeCoordinates.Test

@[expose] public section

/-!
# The exceptional set of a meromorphic scalar is definable
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalSections (D cnumber cplane)
open AffineRings (CPoly)
open CurveComparison SharpLN.LN Boxes Volumes
variable {n : ℕ} {s : Finset ℂ} {f : ℂ → ℂ}

def modulus (s : Finset ℂ) (f : ℂ → ℂ) (z w : ℂ) :=
  ∀ e : ℂ, e ≠ 0 → ∃ d : ℂ,d ≠ 0 ∧ ∀ a b,value s f a b → close a z d → close b w e

theorem modulus_iff {z : ℂ} (h : z ∉ s) :
    modulus s f z (f z) ↔ ContinuousAt f z := by
  rw [← continuousWithinAt_iff_continuousAt (open_line s |>.mem_nhds h),Metric.continuousWithinAt_iff]
  constructor
  · intro he e he'
    obtain ⟨d,hd,ht⟩ := he (e : ℂ) (by exact_mod_cast he'.ne')
    refine ⟨‖d‖,norm_pos_iff.mpr hd,fun x hx hr => ?_⟩
    simpa [close,abs_of_pos he'] using ht x (f x) ⟨hx,rfl⟩ hr
  intro he e he'
  obtain ⟨d,hd,ht⟩ := he ‖e‖ (norm_pos_iff.mpr he')
  refine ⟨(d : ℂ),by exact_mod_cast hd.ne',fun a b hb ha => ?_⟩
  rw [hb.2]
  exact ht hb.1 (by simpa [close,abs_of_pos hd] using ha)

theorem defined_modulus (h : Converse.Def Leaves (Graph s f)) {z w : RealSpace n → ℂ}
    (hz : CPoly z) (hw : CPoly w) : D (fun x => modulus s f (z x) (w x)) := by
  let l (k : ℕ) := Copy.left k 2
  let v (k : ℕ) := cnumber.copy (Copy.right k 2)
  have hp (k : ℕ) := (D.signs ((v k).eqv (CPoly.const 0))).neg
  apply all
  apply (hp n).imp
  apply ex
  apply (hp (n+2)).both
  apply all
  apply all
  let ha := (v (n+2+2)).copy (l (n+2+2+2))
  let hb := v (n+2+2+2)
  let t := (l (n+2+2)).comp (l (n+2+2+2))
  let u := (l (n+2)).comp t
  exact (values h ha hb).imp ((test ha (hz.copy ((l n).comp u)) ((v _).copy t)).imp
    (test hb (hw.copy ((l n).comp u)) ((v _).copy u)))

def bad (s : Finset ℂ) (f : ℂ → ℂ) := {z | z ∉ s ∧ ¬ ContinuousAt f z}

theorem defined_bad (h : Converse.Def Leaves (Graph s f)) : D (fun x => number x ∈ bad s f) := by
  let hz := cnumber.copy (Copy.left 2 2)
  let hw := cnumber.copy (Copy.right 2 2)
  have he := ex (P := fun x w => value s f (number x) w ∧ ¬ modulus s f (number x) w)
    ((values h hz hw).both (defined_modulus h hz hw).neg)
  refine he.iff' fun _ => ⟨?_,?_⟩
  · rintro ⟨_,⟨hx,rfl⟩,hv⟩
    exact ⟨hx,fun ht => hv ((modulus_iff hx).mpr ht)⟩
  rintro ⟨hx,hv⟩
  exact ⟨_,⟨hx,rfl⟩,fun ht => hv ((modulus_iff hx).mp ht)⟩

end SharpPeriods.HodgeCoordinates
