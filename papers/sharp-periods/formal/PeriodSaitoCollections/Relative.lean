module

public import PeriodSaitoCollections.Degrees

@[expose] public section

/-!
# Relative monodromy and limit structures of products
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



omit [Fintype ι] in
theorem power (N : ∀i,End ℂ (V i)) (n : ℕ) (x : space V) (i : ι) :
    (operator N ^ n) x i=(N i ^ n) (x i) := by
  induction n with
  | zero => rfl
  | succ k h =>
    rw [pow_succ',pow_succ']
    exact congrArg (N i) h

theorem relative (N : ∀i,End ℂ (V i)) (W M : Flags V) (h : ∀i,Relative (N i) (W i) (M i)) :
    Relative (operator N) (flag W) (flag M) := by
  refine ⟨MixedProducts.bounded _ (fun i => (h i).weights),MixedProducts.bounded _ (fun i => (h i).relative),
    fun k _ a i => (h i).stable k (a i),fun k _ a i => (h i).move k (a i),?_,?_⟩
  · intro k j x a b
    unfold flag at b ⊢
    rw [←MixedProducts.join] at b ⊢
    intro i
    have z := b i
    rw [power] at z
    exact (h i).injective k j _ ⟨a.1 i,a.2 i⟩ z
  intro k j y b
  choose x a t using fun i => (h i).surjective k j (y i) ⟨b.1 i,b.2 i⟩
  refine ⟨x,⟨fun i => (a i).1,fun i => (a i).2⟩,?_⟩
  unfold flag
  rw [←MixedProducts.join]
  intro i
  rw [Pi.sub_apply,power]
  exact t i

theorem steps (X : ∀i,Mixed (L i)) (A : Spaces V) (s : ∀i,(ofMixed (X i)).Sub (A i)) :
    (ofMixed (mixed X)).Sub (layers A) := by
  intro k
  have e : KashiwaraLimit.restrict (mixed X).W (layers A)=
      flag (fun i => KashiwaraLimit.restrict (X i).W (A i)) :=
    funext fun j => (MixedProducts.meet A (fun i => (X i).W j)).symm
  change DeligneGeometry.Opposed _ (KashiwaraLimit.restrict (mixed X).W (layers A)) _
  rw [e]
  exact MixedProducts.opposed _ _ _ (MixedProducts.split X) k (fun i => s i k)

variable [∀i,FiniteDimensional ℂ (V i)] (D : ∀i,Data (L i)) (X : ∀i,Mixed (L i))

theorem limit (s : ∀i,Limit (D i) (X i)) : Limit (data D) (mixed X) :=
  ⟨congrArg flag (funext fun i => (s i).hodge),relative _ _ _ (fun i => (s i).relative),
    fun k => steps X _ (fun i => (s i).steps k)⟩


end SharpPeriods.SaitoCollections
