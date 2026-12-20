module

public import PeriodMixedProducts

@[expose] public section

/-!
# The total weight and Hodge degree are additive over finite products
-/

noncomputable section

namespace SharpPeriods.SaitoCollections

open Set Function Module
open DeligneGeometry (Mixed)
open MixedSubobjects (ofMixed)
open Hodge (Full Vec intVector)
open SaitoExact (RationalMap)
open RationalHodge (Rational fractions conjugate)
open scoped BigOperators Classical
set_option autoImplicit false
variable {ι : Type} [Fintype ι] {V : ι → Type} [∀i,AddCommGroup (V i)] [∀i,Module ℂ (V i)]
  {L : (i : ι) → Set (V i)}
  {E : Type} [AddCommGroup E] [Module ℂ E] {K : Set E}
open MixedProducts (space lattice Spaces layers flag Flags mixed To From collect combine Generates Separates component)
open SaitoExact (Data Limit Maps)
open KashiwaraGlue (Relative Bounded)
open FiltrationDegree (weight degree rank reverse)
open KashiwaraNumbers (dim)



def separate (A : Spaces V) : layers A ≃ₗ[ℂ] ((i : ι) → A i) where
  toFun x i := ⟨x.val i,x.prop i⟩
  invFun x := ⟨fun i => (x i).val,fun i => (x i).prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [∀i,FiniteDimensional ℂ (V i)]

theorem dimension (A : Spaces V) : dim (layers A)=∑i,dim (A i) := by
  unfold dim
  rw [(separate A).finrank_eq,Module.finrank_pi_fintype,Nat.cast_sum]

theorem total (W : Flags V) (v : ∀i,Bounded (W i)) : weight (flag W) ⊤=∑i,weight (W i) ⊤ := by
  have a : rank (flag W) ⊤=fun k => ∑i,rank (W i) ⊤ k := by
    funext k
    simp only [rank,top_inf_eq,flag,dimension]
  unfold weight
  rw [a]
  exact (FiltrationDegree.sum _ _ _ (fun i => FiltrationDegree.bounded (v i) ⊤)).2

def operator (N : ∀i,End ℂ (V i)) := collect (fun i => (N i).comp (component i))

def data (D : ∀i,Data (L i)) : Data (lattice L) where
  full := MixedProducts.full (fun i => (D i).full)
  W := flag (fun i => (D i).W)
  F := flag (fun i => (D i).F)
  N := operator (fun i => (D i).N)
  bounded := MixedProducts.bounded _ (fun i => (D i).bounded)
  defined k := MixedProducts.defined _ (fun i => (D i).full) (fun i => (D i).defined k)
  reverse := MixedProducts.bounded (fun i => reverse (D i).F) (fun i => (D i).reverse)
  balance := by
    change weight _ ⊤+2*weight (flag (fun i => reverse (D i).F)) ⊤=0
    rw [total _ (fun i => (D i).bounded),total _ (fun i => (D i).reverse),Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => (D i).balance


end SharpPeriods.SaitoCollections
