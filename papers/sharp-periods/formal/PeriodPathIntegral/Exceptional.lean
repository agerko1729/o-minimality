module

public import PeriodCycles.Differential
public import PeriodCycles.Partial
public import PeriodCycles.Smooth
public import PeriodPathCocycles.Edge

@[expose] public section

/-!
# Finitely many exceptions to differentiability of a semialgebraic curve
-/

noncomputable section

namespace SharpPeriods.PathIntegral

open Set Function MeasureTheory Filter PathCocycles
open scoped Topology
set_option autoImplicit false

open SharpLN.LN SharpLN.Delineation Cycles Volumes Boxes
theorem first_injective : Injective (fun x : RealSpace 1 => x 0) :=
  fun _ _ h => funext fun i => by rw [Subsingleton.elim i 0];exact h

theorem finite_of_dense {s : Set (RealSpace 1)} {d : ℕ} (h : Signs s d) (a : Dense sᶜ) : s.Finite := by
  obtain ⟨v,hc,hd,hs⟩ := Tests.budget h
  obtain ⟨t,ht,_,hb⟩ := cylindrical v ⟨hc,hd⟩
  refine ((regions_finite t).subset (image_subset_range (region t) s)).of_finite_image ?_
  have core (x y : RealSpace 1) (hx : x∈s) (hy : region t x=region t y) : ¬ x 0<y 0 := by
    intro hxy
    let f := fun z : RealSpace 1 => z 0
    have p := (region_isCell hb x).connected.2.image f (continuous_apply 0).continuousOn
    have e : Icc (x 0) (y 0) ⊆ f '' region t x :=
      p.Icc_subset ⟨x,reg_refl _ _,rfl⟩ ⟨y,hy.symm ▸ reg_refl _ _,rfl⟩
    obtain ⟨b,hb'⟩ := (nonempty_Ioo.mpr hxy)
    obtain ⟨z,hz,q⟩ := a.exists_mem_open (isOpen_Ioo.preimage (continuous_apply 0))
      (show (f ⁻¹' Ioo (x 0) (y 0)).Nonempty from ⟨fun _ => b,hb'⟩)
    obtain ⟨w,hw,ew⟩ := e ⟨q.1.le,q.2.le⟩
    exact hz ((first_injective ew) ▸ (hs x w (reg_mono ht x hw)).mp hx)
  exact fun x hx y hy e => first_injective (le_antisymm (le_of_not_gt (core y x hy e.symm))
    (le_of_not_gt (core x y hx e)))

variable {m d : ℕ} {g : RealSpace 1 → RealSpace m}

theorem signs (h : Signs (mapGraph univ g) d) : ∃ e,Signs {x | ¬DifferentiableAt ℝ g x} e := by
  let u : RealSpace (1+1*m) → RealSpace 0 := fun _ => 0
  have hu : Copy u := ⟨Fin.elim0,fun _ i => Fin.elim0 i⟩
  have v := Tests.exBlock (Jet.valid_signs (k:=0) (n:=1) h hu (Copy.left 1 (1*m)) (Copy.right 1 (1*m)))
  have s (a : RealSpace 0) : Jet.slice (k:=0) (n:=1) g a=g := by
    funext z
    exact congrArg g (Fin.append_left_nil a z rfl)
  simp only [mem_ofPred_eq,initial_append,suffix_append,s,Jet.valid_iff] at v
  have r : {x | ∃ b,HasFDerivAt g (Jet.decode b) x} = {x | DifferentiableAt ℝ g x} := by
    ext x
    exact ⟨fun ⟨_,a⟩ => a.differentiableAt,
      fun a => ⟨Jet.encode (fderiv ℝ g x),by rw [Jet.decode_encode];exact a.hasFDerivAt⟩⟩
  rw [r] at v
  exact ⟨_,Tests.compl v⟩

theorem exceptional (h : Signs (mapGraph univ g) d) : {x | ¬DifferentiableAt ℝ g x}.Finite := by
  obtain ⟨_,e⟩ := signs h
  refine finite_of_dense e (Measure.dense_of_ae (μ:=volume) ?_)
  filter_upwards [Cycles.analytic_ae h] with x hx
  exact not_not.mpr ((hx (mem_univ _)).differentiableAt (by simp))


end SharpPeriods.PathIntegral
