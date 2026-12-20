module

public import PeriodCompactMotion.Class

@[expose] public section

/-!
# Absolute cohomology and the endpoint kernel for a finite marked set
-/

noncomputable section

namespace SharpPeriods.CompactMotion

open Set Filter CategoryTheory
open Cycles.Chains Cycles.Transport RelativeBetti PureCup PureDisk
open RelativePotential (RepresentsForm Potential)
open scoped Classical Topology
set_option autoImplicit false
variable {X Y : TopCat.{0}} {M : Set X} {N : Set Y}
open DeligneRational (dual)
open DelignePairWeights (forget)
open Function (Injective Surjective)


open DelignePairWeights (pull)
theorem at_constant {f : Raw X 1} (t : diff f=0) (x : X) : f (ContinuousMap.const _ x)=0 := by
  have p := three f (ContinuousMap.const _ x)
  rw [t,Pi.zero_apply] at p
  change 0=f (ContinuousMap.const _ x)-f (ContinuousMap.const _ x)+f (ContinuousMap.const _ x) at p
  simpa using p.symm

variable [T1Space X] (m : M.Finite)
include m
theorem points {f : Raw X 1} (t : diff f=0) : Cycle M f := by
  refine ⟨t,fun σ h => ?_⟩
  have := m.fintype
  let a : C(Delta 1,M) := ⟨fun z => ⟨σ z,h z⟩,σ.continuous.subtype_mk _⟩
  have u := (isPreconnected_range a.continuous).subsingleton
  have e : σ=ContinuousMap.const _ (atV σ 0) :=
    ContinuousMap.ext (fun z => congrArg Subtype.val (u (mem_range_self z) (mem_range_self (.single 0))))
  rw [e,at_constant t]

theorem onto : Surjective (DelignePairWeights.pull M 1) := by
  intro v
  obtain ⟨f,t⟩ := PureCup.exists_rep v
  let p := points m t.closed
  exact ⟨cls p,PureCup.unique (reads p).absolute t⟩

def endpoint : (X → ℂ) →ₗ[ℂ] dual M 1 where
  toFun p := cls (points m (coboundary p).closed)
  map_add' p q := by
    have e : delta (p+q)=delta p+delta q := by ext σ;simp only [delta,Pi.add_apply];ring
    exact (reads _).unique (e.symm ▸ (reads (points m (coboundary p).closed)).add (reads (points m (coboundary q).closed)))
  map_smul' t p := by
    have e : delta (t • p)=t • delta p := by ext σ;simp [delta,mul_sub]
    exact (reads _).unique (e.symm ▸ scale (reads (points m (coboundary p).closed)) t)

theorem change (p : X → ℂ) : RepresentsForm (delta p) (endpoint m p) := reads (points m (coboundary p).closed)
theorem change_equal {p q : X → ℂ} (h : EqOn p q M) : endpoint m p=endpoint m q := by
  apply sub_eq_zero.mp
  rw [←map_sub]
  exact (change m _).unique (RelativePotential.increment (p-q) (fun y hy => sub_eq_zero.mpr (h hy)))

theorem kernel : (DelignePairWeights.pull M 1).ker=(endpoint m).range := by
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨a,rfl⟩ := DeligneRational.onto M 1 x
    have t := RelativePotential.evaluation a
    have v := t.absolute
    rw [LinearMap.mem_ker.mp hx] at v
    obtain ⟨p,e⟩ := RelativePotential.exact_delta v
    exact ⟨p,(change m p).unique (e.symm ▸ t)⟩
  rintro _ ⟨p,rfl⟩
  exact PureCup.unique (change m p).absolute (coboundary p)


end SharpPeriods.CompactMotion
