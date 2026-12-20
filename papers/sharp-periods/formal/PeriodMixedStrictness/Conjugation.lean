module

public import PeriodMixedStrictness.Fiber

@[expose] public section

/-!
# Lifting both opposed filtrations on a rational weight grade
-/

noncomputable section

open Set Function Module
open scoped Classical

namespace SharpPeriods.MixedStrictness

open CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison
open scoped AlgebraicGeometry Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P)

open Hodge.Decomposition MixedComparison
variable {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth)
  (t : Graded D.identify B) (x : Schemes.Point S) (i : Fin l)

open RationalHodge
variable (r : RationalData (data t))

abbrev starV {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (x : Schemes.Point S) :=
  conjugate (P.lattice.full x)

abbrev upper := W D B x i.succ
abbrev pr := (sub D.identify B x i).mkQ
abbrev barF (p : ℤ) := (F D B x p).comap (starV P x)

def starW := conjugate (quotient (P.lattice.full x) (upper D B x i) (defined r x i.succ)).1

theorem star_eq (a : upper D B x i) : (starW D B t x i r a).val = starV P x a.val :=
  (restricts (P.lattice.full x) _ (defined r x i.succ) a).symm

theorem shadow (a : upper D B x i) :
    pr D B x i (starW D B t x i r a) = (t.H x i).conjugate (pr D B x i a) := by
  have he : (t.H x i).conjugate = conjugate (full (weights t) r x i) := unique (weights t) r x i
  rw [he]
  exact (induces (P.lattice.full x) _ _ ((weights t).le x i) (defined r x i.castSucc) (defined r x i.succ) a).symm

theorem zero_iff (a : upper D B x i) : pr D B x i a = 0 ↔ a.val ∈ W D B x i.castSucc :=
  Submodule.Quotient.mk_eq_zero _

theorem level_iff (p : ℤ) (v : gr D.identify B x i) :
    v ∈ (t.H x i).pure.tail (index D B i p) ↔
      ∃ a : upper D B x i, a.val ∈ F D B x p ∧ pr D B x i a = v := by
  constructor
  · intro hv
    obtain ⟨a,rfl⟩ := (sub D.identify B x i).mkQ_surjective v
    obtain ⟨b,hb,c,hc,he⟩ := Submodule.mem_sup.mp ((quotient_step D B t x i p a).mpr hv)
    refine ⟨⟨c,hc.1⟩,hc.2,(Submodule.Quotient.eq _).mpr ?_⟩
    change c - a.val ∈ W D B x i.castSucc
    rw [← he,show c - (b + c) = -b by abel]
    exact (W D B x i.castSucc).neg_mem hb
  rintro ⟨a,ha,rfl⟩
  exact (quotient_step D B t x i p a).mp (Submodule.mem_sup_right ⟨a.property,ha⟩)

include r in
theorem bar_iff (p : ℤ) (v : gr D.identify B x i) :
    v ∈ ((t.H x i).pure.tail (index D B i p)).comap (t.H x i).conjugate ↔
      ∃ a : upper D B x i, a.val ∈ barF D B x p ∧ pr D B x i a = v := by
  change (t.H x i).conjugate v ∈ (t.H x i).pure.tail _ ↔ _
  rw [level_iff]
  constructor
  · rintro ⟨a,ha,he⟩
    refine ⟨starW D B t x i r a,?_,by rw [shadow,he,(t.H x i).invol]⟩
    change starV P x _ ∈ F D B x p
    rw [star_eq,show starV P x (starV P x a.val) = a.val from involution _ _]
    exact ha
  rintro ⟨a,ha,rfl⟩
  exact ⟨starW D B t x i r a,by rw [star_eq]; exact ha,shadow D B t x i r a⟩

end SharpPeriods.MixedStrictness
