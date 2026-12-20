module

public import PeriodRelativeBettiComplex.Object
public import PeriodCycles.Small

@[expose] public section

/-!
# Supports on an augmented diagram over a fixed space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set Cycles.Chains CategoryTheory
open scoped Classical

variable {X : TopCat.{0}}

def inside (A : Set X) : Submodule ℂ (Chains X) where
  carrier := {z | ∀ n, z n ∈ supports (within A n)}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' a b i := Submodule.add_mem _ (a i) (b i)
  smul_mem' a _ b i := Submodule.smul_mem _ a (b i)

theorem inside_d {A : Set X} {x : Chains X} (h : x ∈ inside A) : (singular X).d x ∈ inside A := by
  intro n
  obtain ⟨c,hc⟩ := (mapping_range A (n+1)).ge (h (n+1))
  change boundary X n (x (n+1)) ∈ _
  rw [← hc,boundary_mapping,← mapping_range]
  exact ⟨_,rfl⟩

theorem inside_send {A : Set X} {Y : TopCat.{0}} {U : Set Y} {f : C(X,Y)} (hf : MapsTo f A U)
    {x : Chains X} (h : x ∈ inside A) : send f x ∈ inside U :=
  fun n => supports_push (S := within A n) (T := within U n) (f := fun σ => f.comp σ)
    (fun _ e i => hf (e i)) (h n)

structure Over (D : Object) (Y : TopCat.{0}) where
  p : ∀ i, C(D.X i,Y)
  law : ∀ n j x, p n (D.face n j x) = p (n+1) x

namespace Over

variable {D : Object} {Y : TopCat.{0}} (p : Over D Y) {U V : Set Y}

abbrev on (U : Set Y) (i : ℕ) := inside (p.p i ⁻¹' U)

def window (U : Set Y) : Submodule ℂ D.chains.V where
  carrier := {z | ∀ i, z i ∈ p.on U i}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' h e i := Submodule.add_mem _ (h i) (e i)
  smul_mem' a _ h i := Submodule.smul_mem _ a (h i)

theorem mono (h : U ⊆ V) : p.window U ≤ p.window V :=
  fun _ e i j _ h' x => h (e i j h' x)

theorem all (z : D.chains.V) : z ∈ p.window univ := fun _ _ _ _ _ => mem_univ _

theorem meet {z : D.chains.V} (h : z ∈ p.window U) (g : z ∈ p.window V) : z ∈ p.window (U ∩ V) :=
  fun i j _ e x => ⟨h i j e x,g i j e x⟩

theorem step (i : ℕ) {z : Chains (D.X (i+1))} (h : z ∈ p.on U (i+1)) : D.rows.step i z ∈ p.on U i := by
  rw [show D.rows.step i z = _ from alternate (D.faces.face i) z]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (inside_send ?_ h)
  intro x hx
  exact (congrArg (· ∈ U) (p.law i j x)).mpr hx

theorem lowers {z : D.chains.V} (h : z ∈ p.window U) : D.chains.d z ∈ p.window U :=
  fun i => Submodule.add_mem _ (p.step i (h _)) (Submodule.smul_mem _ _ (inside_d (h i)))

def fills (k : ℤ) (U V : Set Y) := ∀ z ∈ D.chains.cycles k, z ∈ p.window U →
  ∃ a ∈ D.chains.grade (k+1), a ∈ p.window V ∧ D.chains.d a = z

def exactOn (U : Set Y) := ∀ k, p.fills k U U

theorem entire (h : p.exactOn univ) : D.Exact := by
  intro k z hz
  obtain ⟨a,ha,_,he⟩ := h k z hz (p.all z)
  exact ⟨a,ha,he⟩

end Over

end SharpPeriods.Hyperdescent
