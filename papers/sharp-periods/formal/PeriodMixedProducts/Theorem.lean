module

public import PeriodMixedProducts.Polarized

@[expose] public section

/-!
# Universal rational mixed structure sandwiched between two geometric presentations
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

open DeligneEffective (Effective)
open DeligneGradedPolarization (All)

structure Result (M : ∀i,Mixed (L i)) (N : ∀j,Mixed (J j)) (X : Mixed K) : Prop where
  lifting : ∀i,(M i).Maps X (p i)
  testing : ∀j,X.Maps (N j) (q j)
  generated : ∀X':Mixed K,(∀i,(M i).Maps X' (p i)) → X'=X
  separated : ∀X':Mixed K,(∀j,X'.Maps (N j) (q j)) → X'=X
  direct : ∀k,X.W k=(⨆i,((M i).W k).map (p i)) ∧ X.F k=(⨆i,((M i).F k).map (p i))
  inverse : ∀k,X.W k=(⨅j,((N j).W k).comap (q j)) ∧ X.F k=(⨅j,((N j).F k).comap (q j))
  quotient : (∀i,Effective (M i)) → (∀i,All (M i)) → Effective X ∧ All X
  sub : (∀j,Effective (N j)) → (∀j,All (N j)) → Effective X ∧ All X

theorem criterion (h : Full K) (a : ∀i,RationalMap (p i) (L i) K) (b : ∀j,RationalMap (q j) K (J j))
    (u : Generates p) (v : Separates q) :
    (∃! X : Mixed K,Result p q M N X) ↔ ∀i j,(M i).Maps (N j) ((q j).comp (p i)) := by
  constructor
  · rintro ⟨X,t,_⟩ i j;exact compose (t.lifting i) (t.testing j)
  intro s
  obtain ⟨X,⟨e,w⟩,_⟩ := present p q h a b u v s
  exact ⟨X,⟨e,w,push_unique p u e,pull_unique q v w,push p u e,pull q v w,descent p e u,
    fun t z => ⟨effective q w v t,polarized q w v t z⟩⟩,fun D t => push_unique p u e D t.lifting⟩

def Claims : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {V : ι → Type}
    [∀i,AddCommGroup (V i)] [∀i,Module ℂ (V i)] {U : κ → Type} [∀i,AddCommGroup (U i)] [∀i,Module ℂ (U i)]
    {L : (i : ι) → Set (V i)} {J : (i : κ) → Set (U i)} {E : Type} [AddCommGroup E] [Module ℂ E] {K : Set E}
    (M : ∀i,Mixed (L i)) (N : ∀j,Mixed (J j)) (p : To V E) (q : From E U),
    Full K → (∀i,RationalMap (p i) (L i) K) → (∀j,RationalMap (q j) K (J j)) →
    Generates p → Separates q → ((∃! X : Mixed K,Result p q M N X) ↔ ∀i j,(M i).Maps (N j) ((q j).comp (p i)))

theorem verified : Claims := fun _ _ p q => criterion p q


end SharpPeriods.MixedProducts
