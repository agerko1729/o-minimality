module

public import PeriodDeligneCech
public import PeriodPurePositive

@[expose] public section

/-! # Ordinary singular cocycles and the actual dual Betti cohomology. -/

noncomputable section

open Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureCup
open Cycles.Chains Cycles.Transport RelativeBetti
variable {X : TopCat.{0}} {n : ℕ}

abbrev P (X : TopCat.{0}) := pair (∅ : Set X)
abbrev V (X : TopCat.{0}) (n : ℕ) := Cohomology (P X) n
abbrev Raw (X : TopCat.{0}) (n : ℕ) := Simp X n → ℂ

def diff (f : Raw X n) (σ : Simp X (n+1)) : ℂ := ∑i,sign i * f (face σ i)
def Reads (f : Raw X n) (x : V X n) :=
  ∀c y, Represents ∅ n c y → extend f c = x y

@[simp] theorem extend_zero : extend (0:Raw X n) = 0 := ext_atoms fun _ => by simp

theorem d_eval (f : Raw X n) : extend (diff f) = (extend f).comp (boundary X n) := by
  apply ext_atoms
  intro σ
  simp [diff,boundary_atom]

theorem unique {x y : V X n} {f : Raw X n} (a : Reads f x) (b : Reads f y) : x=y := by
  apply LinearMap.ext
  intro z
  obtain ⟨c,hc⟩ := Cycles.Chains.representative ∅ n z
  exact (a c z hc).symm.trans (b c z hc)

theorem exists_class {f : Raw X n} (a : diff f=0) : ∃x,Reads f x := by
  have k : (residue (∅:Set X) n).ker ≤ (extend f).ker := by
    intro x hx
    obtain ⟨b,rfl⟩ := (Cochains.bounds_iff x).mp hx
    change ((extend f).comp (boundary X n)) b=0
    rw [←d_eval,a]
    simp
  obtain ⟨g,hg⟩ := Cochains.factor _ _ k
  exact ⟨g.comp (Cycles.Chains.image ∅ n),fun c _ p =>
    (DFunLike.congr_fun hg c).symm.trans (congrArg g p)⟩

theorem Reads.closed {x : V X n} {f : Raw X n} (a : Reads f x) : diff f=0 := by
  funext σ
  have p := residue_boundary (∅:Set X) n (atom σ)
  have e := a _ 0 (p.trans (map_zero _).symm)
  change ((extend f).comp (boundary X n)) (atom σ) = x 0 at e
  rwa [←d_eval,extend_atom,map_zero] at e

def scalar (f : Kronecker.Cocycles (DeligneRational.S (∅:Set X) n)) : Raw X n :=
  fun σ => f.val (rel ∅ n (atom σ))

theorem evaluation (f : Kronecker.Cocycles (DeligneRational.S (∅:Set X) n)) :
    Reads (scalar f) (DeligneRational.functional ∅ n f) := by
  have e : extend (scalar f) = f.val.comp (rel ∅ n) := ext_atoms fun σ => extend_atom _ σ
  intro c y h
  rw [e]
  exact (DeligneRational.evaluation ∅ n f h).symm

theorem exists_rep (x : V X n) : ∃f,Reads f x := by
  obtain ⟨f,rfl⟩ := DeligneRational.onto ∅ n x
  exact ⟨_,evaluation f⟩

theorem zero : Reads (0:Raw X n) 0 := by
  intro c y _
  simp

theorem Reads.add {x y : V X n} {f g : Raw X n} (a : Reads f x) (b : Reads g y) : Reads (f+g) (x+y) := by
  have e : extend (f+g)=extend f+extend g := ext_atoms fun σ => by simp
  intro c z h
  rw [e,LinearMap.add_apply,a c z h,b c z h];rfl

theorem Reads.smul {x : V X n} {f : Raw X n} (a : Reads f x) (t : ℂ) : Reads (t • f) (t • x) := by
  have e : extend (t • f)=t • extend f := ext_atoms fun σ => by simp
  intro c z h
  rw [e,LinearMap.smul_apply,a c z h];rfl

theorem Reads.sub {x y : V X n} {f g : Raw X n} (a : Reads f x) (b : Reads g y) : Reads (f-g) (x-y) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using a.add (b.smul (-1))

theorem exact_iff (f : Raw X (n+1)) : Reads f 0 ↔ ∃g:Raw X n,diff g=f := by
  constructor
  · intro h
    have k : (boundary X n).ker ≤ (extend f).ker := by
      intro c hc
      obtain ⟨x,hx⟩ := ((Cochains.cycle_iff _).mpr (show fullBoundary X (n+1) c = 0 from hc)).represents
      exact h c x hx
    obtain ⟨g,hg⟩ := Cochains.factor _ _ k
    let a := fun σ => g (atom σ)
    have e : extend a = g := ext_atoms fun σ => extend_atom _ σ
    refine ⟨a,funext fun σ => ?_⟩
    rw [←extend_atom (diff a),d_eval,e,hg,extend_atom]
  rintro ⟨g,rfl⟩ c y p
  rw [d_eval,LinearMap.comp_apply,Cochains.empty_zero (boundary_relative ∅ n p),map_zero];rfl

end SharpPeriods.PureCup
