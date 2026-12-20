module

public import PeriodHodgeFlags.Frame

@[expose] public section

/-!
# Regular homogeneous coordinates have definable meromorphic ratios
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeFlags

open AffineRings RationalSections Boxes Volumes CurveComparison
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] (E : Affine R)

theorem fraction (a b : R) : Defined E (fun x => x a / x b) := by
  let l := Copy.left 2 E.dim
  let r := Copy.right 2 E.dim
  let s := (E.polynomial a).copy r
  let t := (E.polynomial b).copy r
  let v := cnumber.copy l
  let ht := D.signs (t.eqv (CPoly.const 0))
  let hd := (ht.imp (D.signs (v.eqv (CPoly.const 0)))).both (ht.neg.imp (D.signs ((v.mul t).eqv s)))
  have he : D (fun w : SharpLN.LN.RealSpace (2+E.dim) =>
      E.value a (suffix w) / E.value b (suffix w) = number (initial w)) := by
    refine hd.iff' fun w => ?_
    change ((_ = 0 → _ = 0) ∧ (_ ≠ 0 → _ * _ = _)) ↔ _
    by_cases h : E.value b (suffix w) = 0
    · simp [h,eq_comm]
    rw [div_eq_iff h]
    simp [h,eq_comm]
  refine (D.both (Converse.Def.copy (D.signs (E.described ⊥)) r) he).iff' fun w => ?_
  constructor
  · rintro ⟨hx,hh⟩
    obtain ⟨x,_,hz⟩ := E.locus_iff.mp hx
    exact ⟨x,hz,by simpa only [← hz,E.value_store] using hh⟩
  rintro ⟨x,hx,hv⟩
  exact ⟨by change suffix w ∈ E.locus ⊥; rw [← hx]; exact E.store_mem bot_le,by simpa only [← hx,E.value_store] using hv⟩

end SharpPeriods.HodgeFlags
