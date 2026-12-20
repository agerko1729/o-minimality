module

public import PeriodRelativePotential.Maximum

@[expose] public section

/-!
# Uniqueness of the singular cocycle with holomorphic increments
-/

noncomputable section

namespace SharpPeriods.RelativePotential

open Set Function Filter CategoryTheory AlgebraicGeometry
open AlgebraicBundleSheet AlgebraicBundleLine Schemes
open PureCup PureDisk Cycles.Chains
open scoped Topology Classical AffineRings Schemes
set_option autoImplicit false
variable {X Y : Space} {R J : Type} [CommRing R] [Algebra ℂ R] [Fintype J]
  (D : Sheet ℂ R J) (a : affine R ⟶ X)
open AlgebraicBundle (Op)
open PureCharts (cm)
open DeligneCech (points)
open PureLocal (pull)
variable (f : Raw (points X) 1)


variable {f} {g : Raw (points X) 1}
theorem Analytic.combine (t : Analytic f) (u : Analytic g) (r s : ℂ) : Analytic (r • f+s • g) := by
  intro x
  obtain ⟨U,p,h⟩ := t x
  obtain ⟨V,q,k⟩ := u x
  refine ⟨U⊓V,⟨p,q⟩,fun O e K _ F y => ?_⟩
  obtain ⟨a,ha,A,j,v⟩ := h O (e.trans inf_le_left) K F y
  obtain ⟨b,hb,B,l,w⟩ := k O (e.trans inf_le_right) K F y
  refine ⟨fun z => r*a z+s*b z,(analyticAt_const.mul ha).add (analyticAt_const.mul hb),A∩B,
    inter_mem j l,fun σ hσ => ?_⟩
  change r*pull _ f σ+s*pull _ g σ=_
  rw [v σ (fun i => (hσ i).1),w σ (fun i => (hσ i).2)]
  simp only [delta,Function.comp_apply]
  ring

theorem Analytic.sub (t : Analytic f) (u : Analytic g) : Analytic (f-g) := by
  simpa only [one_smul,neg_one_smul,sub_eq_add_neg] using t.combine u 1 (-1)

theorem Analytic.unique [Smooth X.hom] [CompactSpace (Point X)] (t : Analytic f) (u : Analytic g)
    {v : PureCup.V (points X) 1} (a : Reads f v) (b : Reads g v) : f=g := by
  obtain ⟨w,e⟩ := exact_delta (show Reads (f-g) 0 by simpa only [sub_self] using a.sub b)
  have q := maximum w (e.symm ▸ t.sub u)
  exact sub_eq_zero.mp (e.symm.trans q)


end SharpPeriods.RelativePotential
