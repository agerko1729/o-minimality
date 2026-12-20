module

public import PeriodPureCup.Product

@[expose] public section

/-! # The alternating bilinear cup pairing on the dual singular homology. -/

noncomputable section

open Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureCup
open Cycles.Chains Cycles.Transport RelativeBetti
variable {X : TopCat.{0}} {n : ℕ}

theorem Reads.left {f g f' : Raw X 1} {x y : V X 1} {u : V X 2}
    (h : Reads (prod f g) u) (hf : Reads f x) (hf' : Reads f' x) (hg : Reads g y) :
    Reads (prod f' g) u := by
  have e := hf'.sub hf
  rw [sub_self] at e
  obtain ⟨t,ht⟩ := (exact_iff _).mp e
  simpa only [ht,map_sub,LinearMap.sub_apply,sub_add_cancel,zero_add] using (left_exact t g hg.closed).add h

theorem Reads.flip {f g : Raw X 1} {x y : V X 1} {u : V X 2}
    (h : Reads (prod f g) u) (hf : Reads f x) (hg : Reads g y) : Reads (prod g f) (-u) := by
  simpa using (symmetric hg.closed hf.closed).sub h

theorem canonical (x y : V X 1) : ∃u : V X 2,
    ∀f g,Reads f x → Reads g y → Reads (prod f g) u := by
  obtain ⟨f,hf⟩ := exists_rep x
  obtain ⟨g,hg⟩ := exists_rep y
  obtain ⟨u,hu⟩ := exists_class (closed hf.closed hg.closed)
  refine ⟨u,fun a b ha hb => ?_⟩
  simpa only [neg_neg] using ((((hu.left hf ha hg).flip ha hg).left hg hb ha).flip hb ha)

def product (x y : V X 1) : V X 2 := (canonical x y).choose

theorem reads {f g : Raw X 1} {x y : V X 1} (a : Reads f x) (b : Reads g y) :
    Reads (prod f g) (product x y) := (canonical x y).choose_spec f g a b

theorem anti (x y : V X 1) : product x y= - product y x := by
  obtain ⟨f,hf⟩ := exists_rep x
  obtain ⟨g,hg⟩ := exists_rep y
  exact unique (reads hf hg) ((reads hg hf).flip hg hf)

theorem add (x y z : V X 1) : product (x+y) z = product x z + product y z := by
  obtain ⟨f,hf⟩ := exists_rep x
  obtain ⟨g,hg⟩ := exists_rep y
  obtain ⟨a,ha⟩ := exists_rep z
  refine unique (reads (hf.add hg) ha) ?_
  rw [map_add,LinearMap.add_apply]
  exact (reads hf ha).add (reads hg ha)

theorem smul (r : ℂ) (x y : V X 1) : product (r • x) y=r • product x y := by
  obtain ⟨f,hf⟩ := exists_rep x
  obtain ⟨g,hg⟩ := exists_rep y
  refine unique (reads (hf.smul r) hg) ?_
  rw [map_smul,LinearMap.smul_apply]
  exact (reads hf hg).smul r

def cup (X : TopCat.{0}) : V X 1 →ₗ[ℂ] V X 1 →ₗ[ℂ] V X 2 :=
  LinearMap.mk₂ ℂ product add smul
    (fun a b c => by rw [anti a,add,anti a b,anti a c,neg_add])
    (fun t a b => by rw [anti a,smul,anti a b,smul_neg])

theorem criterion {f g : Raw X 1} {x y : V X 1} (a : Reads f x) (b : Reads g y) :
    cup X x y=0 ↔ ∃u:Raw X 1,diff u=prod f g := by
  rw [←exact_iff]
  exact ⟨fun e => e ▸ reads a b,fun h => unique (reads a b) h⟩

end SharpPeriods.PureCup
