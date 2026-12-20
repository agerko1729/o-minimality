module

public import PeriodCurveAlgebraicity.Hypersurface

@[expose] public section

/-!
# A polynomial relation on each real coordinate of a tame path
-/

noncomputable section

namespace SharpPeriods.CurveAlgebraicity

open Set Function Filter
open SharpLN.LN AlgebraicBundleSheet Cycles Cycles.Chains Volumes Boxes Charts
open scoped BigOperators Classical Topology
set_option autoImplicit false

open SharpPeriods.Stokes.Description (Poly Described)
variable {m : ℕ} (U : Set (RealSpace m)) (i j : Fin m)

def shadow : Set (RealSpace 2) := {v | ∃x,x∈U ∧ v 0=x i ∧ v 1=x j}

theorem projects (h : Described (·∈U)) : Described (·∈shadow U i j) := by
  apply Described.ex
  rintro k p u ⟨e,r⟩ a
  have g (l:Fin 2) : Poly (fun x => p x l) := by simp_rw [r]; exact Poly.var _
  exact (h.pull a).both (((g 0).eqv (a i)).both ((g 1).eqv (a j)))

theorem nowhere (s : ∀x∈U,∀y∈U,x i=y i → x j=y j) : interior (shadow U i j)=∅ := by
  apply subset_empty_iff.mp
  intro v hv
  obtain ⟨x,hx,u,w⟩ := interior_subset hv
  have c : Continuous (fun t : ℝ => update v 1 t) := by fun_prop
  have a : ∀ᶠ t in 𝓝 (v 1),update v 1 t∈shadow U i j := by
    apply c.continuousAt
    simpa using mem_interior_iff_mem_nhds.mp hv
  obtain ⟨t,⟨y,hy,e,f⟩,ht⟩ := ((a.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s:={v 1}ᶜ))).exists
  simp at e f
  exact ht (f.trans ((s y hy x hx (e.symm.trans u)).trans w.symm))

theorem relation (h : Described (·∈U)) (s : ∀x∈U,∀y∈U,x i=y i → x j=y j) :
    ∃p:RPoly 2,p≠0 ∧ ∀x∈U,MvPolynomial.eval ![x i,x j] p=0 := by
  obtain ⟨p,hp,q⟩ := hypersurface (projects U i j h) (nowhere U i j s)
  exact ⟨p,hp,fun x a => q _ ⟨x,a,rfl,rfl⟩⟩


end SharpPeriods.CurveAlgebraicity
