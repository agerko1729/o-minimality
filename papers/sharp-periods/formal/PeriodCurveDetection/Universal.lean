module

public import PeriodCurveDetection.Restriction

@[expose] public section

/-!
# Relative degree one of every separated finite type complex pair is detected on a single closed curve
-/

noncomputable section

namespace SharpPeriods.CurveDetection

open Set Function CategoryTheory AlgebraicGeometry Schemes
open TopologicalSpace (Closeds)
open DeligneClosedSupports (source inclusion support)
open DeligneCurveDimension (Small)
open DeligneDimensionOne (degree)
open scoped Schemes Classical Topology
set_option autoImplicit false
open CurveClosures (Narrow)
open Cycles.Chains

open scoped AffineRings

open DeligneClosedSupports (complex)
open CurveComparisons (Site curve Detected To)
variable (A:Site)

theorem represents (v:H A.M 1) :
    ∃Z:Closeds A.X.left,Narrow (X:=A.X) Z ∧ ∃c∈supports (within (complex Z) 1),Represents A.M 1 c v := by
  obtain ⟨d,h⟩ := representative _ _ v
  obtain ⟨Z,b,c,p,y,r⟩ := replaces d
  refine ⟨Z,b,c,p,?_⟩
  unfold Represents at h ⊢
  rwa [←r,map_add,residue_boundary,add_zero] at h

theorem detects : ∃Z:Closeds A.X.left,Small (source Z) ∧ Injective ((map A Z).betti 1) := by
  have : FiniteDimensional ℂ (Module.Dual ℂ (H A.M 1)) := inferInstanceAs (FiniteDimensional ℂ (A.H 1))
  have : FiniteDimensional ℂ (H A.M 1) :=
    FiniteDimensional.of_injective (Module.Dual.eval ℂ _) ((Module.Free.chooseBasis ℂ (H A.M 1)).eval_injective)
  let R := Module.finBasis ℂ (H A.M 1)
  choose G t c h a using fun i => represents A (R i)
  obtain ⟨Z,s,z⟩ := together G Finset.univ (fun i _ => t i)
  refine ⟨Z,CurveClosures.small Z s,LinearMap.dualMap_injective_iff.mpr (show Surjective (homology A Z) from ?_)⟩
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [←R.span_eq,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  apply lift A Z (a i)
  exact supports_mono (S:=within (complex (G i)) 1) (fun _ w x => z i (Finset.mem_univ _) (w x)) (h i)

theorem detected : Detected (curve 1) A := by
  obtain ⟨Z,t,p⟩ := detects A
  let g : To (curve 1) A := ⟨⟨sub A Z,t⟩,map A Z⟩
  apply bot_unique
  exact iInf_le_of_le g (LinearMap.ker_eq_bot.mpr p).le


end SharpPeriods.CurveDetection
