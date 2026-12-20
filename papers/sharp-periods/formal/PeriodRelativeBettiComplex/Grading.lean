module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Graded differentials and maps on total singular chains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

/-- The ambient space can contain infinite tuples. Chain groups
in the total complex consist only of homogeneous tuples. -/
structure Complex where
  V : Type
  [add : AddCommGroup V]
  [space : Module ℂ V]
  grade : ℤ → Submodule ℂ V
  negative : ∀ k < 0, grade k = ⊥
  d : V →ₗ[ℂ] V
  lowers : ∀ {k x}, x ∈ grade k → d x ∈ grade (k-1)
  square : ∀ x, d (d x) = 0

attribute [instance] Complex.add Complex.space

namespace Complex

variable (C : Complex)

theorem neg_zero {k : ℤ} {x : C.V} (hx : x ∈ C.grade k) (h : k < 0) : x = 0 := by
  rwa [C.negative k h,Submodule.mem_bot] at hx

abbrev cycles (k : ℤ) := C.grade k ⊓ C.d.ker

def bounds (k : ℤ) := (C.grade (k+1)).map C.d

theorem closed (k : ℤ) : C.bounds k ≤ C.cycles k := by
  rintro _ ⟨x,hx,rfl⟩
  have he := C.lowers hx
  rw [add_sub_cancel_right] at he
  exact ⟨he,C.square x⟩

def Acyclic := ∀ k, C.cycles k ≤ C.bounds k

end Complex

structure Map (C D : Complex) where
  toLinear : C.V →ₗ[ℂ] D.V
  graded : ∀ {k x}, x ∈ C.grade k → toLinear x ∈ D.grade k
  commutes : ∀ x, D.d (toLinear x) = toLinear (C.d x)

namespace Map

variable {C D E : Complex}

instance : CoeFun (Map C D) (fun _ => C.V → D.V) := ⟨fun f => f.toLinear⟩

variable (f : Map C D) (g : Map D E) {k : ℤ} {x : C.V}

theorem cycle (h : x ∈ C.cycles k) : f x ∈ D.cycles k :=
  ⟨f.graded h.1,(f.commutes x).trans ((congrArg f h.2).trans (map_zero f.toLinear))⟩

theorem bound (h : x ∈ C.bounds k) : f x ∈ D.bounds k := by
  obtain ⟨y,hy,rfl⟩ := h
  exact ⟨f y,f.graded hy,f.commutes y⟩

def id (C : Complex) : Map C C := ⟨LinearMap.id,fun h => h,fun _ => rfl⟩

def comp (g : Map D E) (f : Map C D) : Map C E :=
  ⟨g.toLinear.comp f.toLinear,fun h => g.graded (f.graded h),fun x =>
    (g.commutes (f x)).trans (congrArg g (f.commutes x))⟩

@[simp] theorem comp_apply (x : C.V) : g.comp f x = g (f x) := rfl

theorem ext {f g : Map C D} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g
  congr 1
  exact LinearMap.ext h

structure QuasiAt (k : ℤ) : Prop where
  inj : ∀ {x}, x ∈ C.cycles k → f x ∈ D.bounds k → x ∈ C.bounds k
  surj : ∀ {y}, y ∈ D.cycles k → ∃ x ∈ C.cycles k, y - f x ∈ D.bounds k

def Quasi := ∀ k, f.QuasiAt k

end Map

end SharpPeriods.Hyperdescent
