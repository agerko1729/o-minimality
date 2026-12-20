module

public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# The valuation ring of finite complex numbers in an ultraproduct
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open Filter Topology Set
open scoped Topology Classical
namespace Ultra
variable {ι : Type} (U : Ultrafilter ι)

abbrev K := Germ (U : Filter ι) ℂ
abbrev cls : (ι → ℂ) →+* K U := Germ.coeRingHom _
def constants : ℂ →+* K U := (cls U).comp (algebraMap ℂ (ι → ℂ))
scoped instance scalars : Algebra ℂ (K U) := (constants U).toAlgebra

def Bounded (z : K U) := ∃ (v : ι → ℂ) (y : ℂ), cls U v = z ∧ Tendsto v U (𝓝 y)

theorem bounded_iff (v : ι → ℂ) : Bounded U (cls U v) ↔ ∃ y, Tendsto v U (𝓝 y) :=
  ⟨fun ⟨_,y,he,h⟩ => ⟨y,h.congr' (Germ.coe_eq.mp he)⟩,fun ⟨y,h⟩ => ⟨v,y,rfl,h⟩⟩

theorem constant (c : ℂ) : Bounded U (constants U c) := ⟨_,c,rfl,tendsto_const_nhds⟩

theorem ball (v : ι → ℂ) (h : ∀ᶠ i in (U : Filter ι), ‖v i‖ ≤ 1) : Bounded U (cls U v) := by
  have he : (Ultrafilter.map v U : Filter ℂ) ≤ 𝓟 (Metric.closedBall 0 1) := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact h.mono fun _ hi => by simpa only [mem_preimage,Metric.mem_closedBall,dist_zero_right] using hi
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds _ he
  exact ⟨v,y,rfl,hy⟩

def V : ValuationSubring (K U) where
  carrier := {z | Bounded U z}
  zero_mem' := ⟨_,0,rfl,tendsto_const_nhds⟩
  one_mem' := ⟨_,1,rfl,tendsto_const_nhds⟩
  add_mem' := by
    rintro _ _ ⟨u,x,rfl,h⟩ ⟨v,y,rfl,g⟩
    exact ⟨u+v,x+y,map_add _ _ _,h.add g⟩
  neg_mem' := by
    rintro _ ⟨u,x,rfl,h⟩
    exact ⟨-u,-x,map_neg _ _,h.neg⟩
  mul_mem' := by
    rintro _ _ ⟨u,x,rfl,h⟩ ⟨v,y,rfl,g⟩
    exact ⟨u*v,x*y,map_mul _ _ _,h.mul g⟩
  mem_or_inv_mem' := by
    intro z
    induction z using Germ.inductionOn with
    | h v =>
      have h : ∀ᶠ i in (U : Filter ι), ‖v i‖ ≤ 1 ∨ 1 ≤ ‖v i‖ := .of_forall fun _ => le_total _ _
      rcases Ultrafilter.eventually_or.mp h with hl|hr
      · exact Or.inl (ball U v hl)
      right
      rw [← Germ.coe_inv]
      apply ball
      exact hr.mono fun i hi => by rw [Pi.inv_apply,norm_inv]; exact inv_le_one_of_one_le₀ hi

scoped instance convergent : Algebra ℂ (V U) := ((constants U).codRestrict (V U).toSubring (constant U)).toAlgebra

def inc : V U →ₐ[ℂ] K U := { algebraMap (V U) (K U) with commutes' := fun _ => rfl }

variable {A : Type} [CommRing A] [Algebra ℂ A]

def sample (p : ι → A →ₐ[ℂ] ℂ) : A →ₐ[ℂ] K U where
  toRingHom := (cls U).comp (RingHom.pi (fun i => (p i).toRingHom))
  commutes' x := by
    change cls U (fun i => p i (algebraMap ℂ A x)) = cls U (fun _ => x)
    exact congrArg _ (funext fun i => (p i).commutes _)

theorem pre {B : Type} [CommRing B] [Algebra ℂ B] (p : ι → A →ₐ[ℂ] ℂ) (q : B →ₐ[ℂ] A) :
    sample U (fun i => (p i).comp q) = (sample U p).comp q := rfl

end Ultra

end SharpPeriods.RelativeBetti.BaseChange
