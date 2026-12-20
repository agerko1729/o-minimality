module

public import PeriodMixedProducts.Arrows

@[expose] public section

/-!
# Orthogonal direct sums of pure polarized Hodge decompositions
-/

noncomputable section

namespace SharpPeriods.MixedProducts

open Set Function Module DeligneGeometry
open MixedSubobjects (ofMixed)
open Hodge (Full Vec intVector)
open SaitoExact (RationalMap)
open RationalHodge (Rational fractions conjugate)
open scoped BigOperators Classical
set_option autoImplicit false
variable {ι : Type} [Fintype ι] {V : ι → Type} [∀i,AddCommGroup (V i)] [∀i,Module ℂ (V i)]
  {L : (i : ι) → Set (V i)}
  {E : Type} [AddCommGroup E] [Module ℂ E] {K : Set E}

open Hodge.Decomposition (HodgeStructure)
open scoped ComplexOrder
variable {n : ℕ} (A : ∀i,HodgeStructure (V i) n)

theorem supremum {α : Sort*} (e : α → Spaces V) :
    layers (fun i => ⨆j,e j i)=⨆j,layers (e j) := by
  refine le_antisymm ?_ (iSup_le fun j _ h i => Submodule.mem_iSup_of_mem j (h i))
  intro x h
  rw [←Finset.univ_sum_single x]
  refine Submodule.sum_mem _ fun i _ => ?_
  have t : (⨆j,e j i) ≤ (⨆j,layers (e j)).comap (inject i) :=
    iSup_le fun j _ u => Submodule.mem_iSup_of_mem j (single _ i u)
  exact t (h i)

def bar : (space V) →ₗ⋆[ℂ] (space V) where
  toFun x i := (A i).conjugate (x i)
  map_add' x y := funext fun i => (A i).conjugate.map_add (x i) (y i)
  map_smul' r x := funext fun i => (A i).conjugate.map_smulₛₗ r (x i)

def form : LinearMap.BilinForm ℂ (space V) := ∑i,LinearMap.BilinForm.comp (A i).B (component i) (component i)
theorem form_apply (x y : space V) : form A x y=∑i,(A i).B (x i) (y i) := by
  unfold form
  rw [LinearMap.sum_apply,LinearMap.sum_apply]
  rfl

def pure : HodgeStructure (space V) n where
  conjugate := bar A
  invol x := funext fun i => (A i).invol (x i)
  B := form A
  real x y := by
    rw [form_apply,form_apply,star_sum]
    exact Finset.sum_congr rfl fun i _ => (A i).real (x i) (y i)
  symmetric x y := by
    rw [form_apply,form_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (A i).symmetric (x i) (y i)
  H j := layers (fun i => (A i).H j)
  spans := by
    rw [←supremum]
    exact top _ (fun i => (A i).spans)
  conjugation j x t i := (A i).conjugation j (x i) (t i)
  pairs j k t x h y a := by
    rw [form_apply]
    exact Finset.sum_eq_zero fun i _ => (A i).pairs j k t _ (h i) _ (a i)
  positive j x h t := by
    rw [form_apply,Finset.mul_sum]
    have g : ∃i,x i≠0 := by
      by_contra! u
      exact t (funext u)
    obtain ⟨i,v⟩ := g
    refine Finset.sum_pos' ?_ ⟨i,Finset.mem_univ _,(A i).positive j _ (h i) v⟩
    intro k _
    by_cases z : x k=0
    · simp [z]
    exact ((A k).positive j _ (h k) z).le

theorem tail (p : ℕ) : (pure A).pure.tail p=layers (fun i => (A i).pure.tail p) := by
  change (⨆(j:Fin (n+1)) (_:p≤j.val),layers (fun i => (A i).H j))=layers (fun i => ⨆(j:Fin (n+1)) (_:p≤j.val),(A i).H j)
  rw [supremum]
  exact iSup_congr fun j => (supremum _).symm


end SharpPeriods.MixedProducts
