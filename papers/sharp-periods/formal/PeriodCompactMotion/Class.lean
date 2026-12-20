module

public import PeriodRelativePotential.Theorem
public import PeriodRelativeBettiMonodromy.Endpoint

@[expose] public section

/-!
# Descending closed one-cochains to relative cohomology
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


def Cycle (M : Set X) (f : Raw X 1) := diff f=0 ∧ ∀ σ∈within M 1,f σ=0

variable {f g : Raw X 1}
theorem exists_class (h : Cycle M f) : ∃ x:dual M 1,RepresentsForm f x := by
  have k : (residue M 1).ker≤(extend f).ker := by
    intro c hc
    obtain ⟨b,hb⟩ := (residue_eq_zero_iff c).mp hc
    have z : extend f (c-boundary X 1 b)=0 := by
      refine supported_ext (g:=0) ?_ hb
      exact fun σ v => (extend_atom _ σ).trans (h.2 σ v)
    have p : extend f (boundary X 1 b)=0 := by
      change ((extend f).comp (boundary X 1)) b=0
      rw [←d_eval,h.1];simp
    rwa [map_sub,p,sub_zero] at z
  obtain ⟨u,hu⟩ := Cochains.factor _ _ k
  exact ⟨u.comp (Cycles.Chains.image M 1),fun c _ p =>
    (DFunLike.congr_fun hu c).symm.trans (congrArg u p)⟩

def cls (h : Cycle M f) := (exists_class h).choose
theorem reads (h : Cycle M f) : RepresentsForm f (cls h) := (exists_class h).choose_spec

theorem natural {f : Raw Y 1} {v : dual N 1} (q : pair M ⟶ pair N) (h : RepresentsForm f v) :
    RepresentsForm (PureLocal.pull (underlying q) f) (RelativeBetti.pull 1 q v) := by
  have e : extend (PureLocal.pull (underlying q) f)=(extend f).comp (mapping (underlying q) 1) := by
    refine ext_atoms fun σ => ?_
    rw [extend_atom,LinearMap.comp_apply,mapping_atom,extend_atom];rfl
  intro c _ t
  rw [e]
  exact h _ _ (t.map q)

theorem scale {v : dual M 1} (h : RepresentsForm f v) (t : ℂ) : RepresentsForm (t • f) (t • v) := by
  have e : extend (t • f)=t • extend f := ext_atoms fun _ => by simp
  intro c y p
  rw [e,LinearMap.smul_apply,h c y p];rfl

theorem difference {v w : dual M 1} (h : RepresentsForm f v) (t : RepresentsForm g w) :
    RepresentsForm (f-g) (v-w) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (scale t (-1))

theorem cycle {v : dual M 1} (h : RepresentsForm f v) : Cycle M f := by
  refine ⟨h.absolute.closed,fun σ u => ?_⟩
  have j := h (atom σ) 0 ((residue_relative M 1 (supported_atom u)).trans (map_zero _).symm)
  rwa [extend_atom,map_zero] at j


end SharpPeriods.CompactMotion
