module

public import PeriodMixedProducts.Lattice

@[expose] public section

/-!
# Coordinate products of filtered rational subspaces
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


abbrev Spaces (V : ι → Type) [∀i,AddCommGroup (V i)] [∀i,Module ℂ (V i)] := (i : ι) → Submodule ℂ (V i)

def layers (A : Spaces V) : Submodule ℂ (space V) where
  carrier := {x | ∀i,x i∈A i}
  add_mem' a b i := (A i).add_mem (a i) (b i)
  zero_mem' i := (A i).zero_mem
  smul_mem' c _ a i := (A i).smul_mem c (a i)

variable (A B : Spaces V)
omit [Fintype ι] in
theorem single (i : ι) {x : V i} (a : x∈A i) : inject i x∈layers A := by
  intro j
  change Pi.single i x j∈A j
  by_cases e : i=j
  · subst j;simpa using a
  simp [e]

omit [Fintype ι] in
theorem meet : layers (A⊓B)=layers A⊓layers B :=
  le_antisymm (fun _ h => ⟨fun i => (h i).1,fun i => (h i).2⟩) (fun _ h i => ⟨h.1 i,h.2 i⟩)

omit [Fintype ι] in
theorem join : layers (A⊔B)=layers A⊔layers B := by
  refine le_antisymm ?_ (sup_le (fun _ a i => Submodule.mem_sup_left (a i)) (fun _ b i => Submodule.mem_sup_right (b i)))
  intro x h
  choose y u z v t using fun i => Submodule.mem_sup.mp (h i)
  exact Submodule.mem_sup.mpr ⟨y,u,z,v,funext t⟩

omit [Fintype ι] in
theorem bottom (w : ∀i,A i=⊥) : layers A=⊥ := by
  apply bot_unique
  intro x a
  exact funext fun i => by have t := a i;rw [w i] at t;exact t

omit [Fintype ι] in
theorem top (w : ∀i,A i=⊤) : layers A=⊤ := by
  apply top_unique
  intro x _ i;rw [w i];trivial

theorem defined (s : ∀i,Full (L i)) (a : ∀i,Rational (L i) (A i)) : Rational (lattice L) (layers A) := by
  let J := Submodule.span ℂ (RationalHodge.within (lattice L) (layers A))
  let f (i) : A i →ₗ[ℂ] layers A := LinearMap.codRestrict _ ((inject i).comp (A i).subtype) (fun x => single A i x.prop)
  have t (i) : ⊤ ≤ J.comap (f i) := by
    rw [←a i]
    exact Submodule.span_le.mpr fun x u => Submodule.subset_span (in_lattice s i u)
  apply top_unique
  intro x _
  let y (i) : A i := ⟨x.val i,x.prop i⟩
  have w : ∑ i,f i (y i)=x := by
    apply Subtype.ext
    change (layers A).subtype (∑ i,f i (y i))=_
    rw [map_sum]
    exact Finset.univ_sum_single x.val
  rw [←w]
  exact J.sum_mem fun i _ => t i (Submodule.mem_top)


end SharpPeriods.MixedProducts
