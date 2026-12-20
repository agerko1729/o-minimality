module

public import PeriodSaitoCollections.Relative

@[expose] public section

/-!
# Existence and exact formulas for the joint limit on a presented space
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


variable [∀i,FiniteDimensional ℂ (V i)] [FiniteDimensional ℂ E] (D : ∀i,Data (L i)) (T : Data K)
  (p : To V E) (q : From E V) (X : ∀i,Mixed (L i))

omit [FiniteDimensional ℂ E] in
theorem injects (s : ∀i,Maps (q i) T (D i)) : Maps (collect q) T (data D) :=
  ⟨MixedProducts.from_rat q (fun i => (D i).full) (fun i => (s i).rational),
    fun x => funext fun i => (s i).log x,fun k _ b i => (s i).weight k b,fun k _ b i => (s i).hodge k b⟩

omit [FiniteDimensional ℂ E] in
theorem covers (s : ∀i,Maps (p i) (D i) T) : Maps (combine p) (data D) T := by
  refine ⟨MixedProducts.to_rat p T.full (fun i => (s i).rational),?_,
    fun k _ b => (T.W k).sum_mem fun i _ => (s i).weight k (b i),
    fun k _ b => (T.F k).sum_mem fun i _ => (s i).hodge k (b i)⟩
  intro x
  change ∑i,p i ((D i).N (x i))=T.N (∑i,p i (x i))
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => (s i).log (x i))

def Forward (Y : Mixed K) := Limit T Y ∧ (∀i,SaitoExact.Comparison (p i) (D i) T (X i) Y) ∧
  ∀k,T.W k=(⨆i,((D i).W k).map (p i)) ∧ Y.W k=(⨆i,((X i).W k).map (p i)) ∧ T.F k=(⨆i,((D i).F k).map (p i))

def Backward (Y : Mixed K) := Limit T Y ∧ (∀i,SaitoExact.Comparison (q i) T (D i) Y (X i)) ∧
  ∀k,T.W k=(⨅i,((D i).W k).comap (q i)) ∧ Y.W k=(⨅i,((X i).W k).comap (q i)) ∧ T.F k=(⨅i,((D i).F k).comap (q i))

theorem push (s : ∀i,Maps (p i) (D i) T) (u : Generates p) (h : ∀i,Limit (D i) (X i)) :
    ∃! Y, Forward D T p X Y := by
  obtain ⟨Y,⟨t,_,w,f,a⟩,_⟩ := (SaitoExact.verified _ _ _ (covers D T p s)).factor
    ((MixedProducts.onto p).mpr u) _ (limit D X h)
  exact ⟨Y,⟨t,fun i => SaitoExact.comparison (s i) (h i) t,fun k =>
    ⟨(congrFun a k).trans (MixedProducts.generates _ _),(congrFun w k).trans (MixedProducts.generates _ _),
      (congrFun f k).trans (MixedProducts.generates _ _)⟩⟩,fun _ v => SaitoExact.unique v.1 t⟩

theorem pull (s : ∀i,Maps (q i) T (D i)) (u : Separates q) (h : ∀i,Limit (D i) (X i)) :
    ∃! Y, Backward D T q X Y := by
  obtain ⟨Y,⟨t,_,w,f,a⟩,_⟩ := (SaitoExact.verified _ _ _ (injects D T q s)).sub
    ((MixedProducts.into q).mpr u) _ (limit D X h)
  exact ⟨Y,⟨t,fun i => SaitoExact.comparison (s i) t (h i),fun k =>
    ⟨(congrFun a k).trans (MixedProducts.tests _ _),(congrFun w k).trans (MixedProducts.tests _ _),
      (congrFun f k).trans (MixedProducts.tests _ _)⟩⟩,fun _ v => SaitoExact.unique v.1 t⟩


end SharpPeriods.SaitoCollections
