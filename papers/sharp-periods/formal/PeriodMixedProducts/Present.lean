module

public import PeriodMixedProducts.Arrows

@[expose] public section

/-!
# A matrix of comparisons constructs the intermediate mixed structure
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

variable {κ : Type} [Fintype κ] {U : κ → Type} [∀i,AddCommGroup (U i)] [∀i,Module ℂ (U i)]
  {J : (i : κ) → Set (U i)} {M : ∀i,Mixed (L i)} {N : ∀i,Mixed (J i)} {X : Mixed K}
  (p : To V E) (q : From E U)

theorem compose {T B : Type} [AddCommGroup T] [Module ℂ T] [AddCommGroup B] [Module ℂ B]
    {A : Set T} {C : Set B} {Y : Mixed A} {Z : Mixed C} {f : T →ₗ[ℂ] E} {g : E →ₗ[ℂ] B}
    (a : Y.Maps X f) (b : X.Maps Z g) : Y.Maps Z (g.comp f) := by
  refine ⟨?_,fun k _ h => b.weight k (a.weight k h),fun t _ h => b.hodge t (a.hodge t h)⟩
  intro v r
  obtain ⟨m,u,c⟩ := a.rational r
  obtain ⟨n,w,t⟩ := b.rational c
  exact ⟨n*m,Nat.mul_pos w u,by rw [mul_smul,LinearMap.comp_apply,←map_nsmul];exact t⟩

theorem from_incoming (a : (mixed M).Maps X (combine p)) (i : ι) : (M i).Maps X (p i) := by
  have t := compose (inclusion i) a
  rwa [show (combine p).comp (inject i)=p i from LinearMap.ext fun x => value p i x] at t

theorem from_out (a : X.Maps (mixed N) (collect q)) (j : κ) : X.Maps (N j) (q j) :=
  compose a (projection j)

theorem family (s : ∀i j,(M i).Maps (N j) ((q j).comp (p i))) :
    (mixed M).Maps (mixed N) ((collect q).comp (combine p)) := by
  have h (i) : (M i).Maps (mixed N) ((collect q).comp (p i)) := out _ (s i)
  have a := incoming _ h
  rw [show combine (fun i => (collect q).comp (p i))=(collect q).comp (combine p) from ?_] at a
  · exact a
  exact LinearMap.ext fun x => (map_sum (collect q) (fun i => p i (x i)) _).symm

theorem present (h : Full K) (a : ∀i,RationalMap (p i) (L i) K) (b : ∀j,RationalMap (q j) K (J j))
    (u : (⨆i,(p i).range)=⊤) (v : (⨅j,(q j).ker)=⊥)
    (s : ∀i j,(M i).Maps (N j) ((q j).comp (p i))) :
    ∃! X : Mixed K, (∀i,(M i).Maps X (p i)) ∧ (∀j,X.Maps (N j) (q j)) := by
  obtain ⟨X,⟨t,w⟩,r⟩ := SaitoPresentations.factor h (to_rat p h a) (from_rat q (fun j => (N j).full) b)
    ((onto p).mpr u) ((into q).mpr v) (family p q s)
  exact ⟨X,⟨from_incoming p t,from_out q w⟩,fun Z g => r Z ⟨incoming p g.1,out q g.2⟩⟩


end SharpPeriods.MixedProducts
