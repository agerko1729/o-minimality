module

public import PeriodSaitoDiagrams.Comparison

@[expose] public section

/-!
# Filtration identities from strictness and local algebraic generation
-/

noncomputable section

namespace SharpPeriods.SaitoDiagrams

open Set Function Filter CategoryTheory AlgebraicGeometry GeometricPeriods
open Schemes (Space Point)
open DeligneStrata (Structure W F)
open DeligneSystems (slot index weights flags depth Span Layers At lo hi Flat Identifies Realized Admissible travel space lattice)
open DeligneDescentFlags (joint)
open DeligneMorphism (Parallel)
open RationalHodge (Agrees)
open DeligneEffective (Effective)
open MixedComparison (V)
open scoped Classical Topology Schemes
set_option autoImplicit false
variable {S : Space} [Smooth S.hom] {P : Pair S} {M : Structure P} {d l : ℕ} {x y : Point S}
open MixedProducts (Generates Separates)
open BoundaryProjection (Map)
open SaitoPolarizations (Ordinary Column Ready All Preserved)
open DeligneDescentFlags (Maps)
open scoped BigOperators
variable {ι κ : Type} [Fintype ι] [Fintype κ] {Q : ι → Pair S} {R : κ → Pair S}
  {N : ∀i,Structure (Q i)} {H : ∀j,Structure (R j)}
  (f : ∀i,Map (Q i) P) (g : ∀j,Map P (R j))


variable {f g} (a : Lifts f N M) (b : Tests g M H)
  (u : ∀i,Ordinary (N i)) (w : ∀j,Ordinary (H j))

include a in
theorem Lifts.formula (x : Point S) (n p : ℤ) :
    joint M n p x=(MixedProducts.layers (fun i => joint (N i) n p x)).map (MixedProducts.combine (left f x)) := by
  let A := MixedProducts.mixed (fun i => N i x)
  have m : A.Maps (M x) (MixedProducts.combine (left f x)) :=
    MixedProducts.incoming (left f x) (fun i => a.maps i x)
  have t := m.joint n p
  rw [LinearMap.range_eq_top.mpr ((MixedProducts.onto _).mpr (a.gives x)),inf_top_eq,
    inf_comm (A.F p),inf_comm ((M x).F p)] at t
  have h : A.W n ⊓ A.F p=MixedProducts.layers (fun i => joint (N i) n p x) :=
    (MixedProducts.meet (fun i => (N i x).W n) (fun i => (N i x).F p)).symm
  rw [h] at t;exact t.symm

include a u in
theorem Lifts.generated {s : ℤ} (D : PerversePeriods.Realization P s) (n p : ℤ) :
    MixedFlags.Generated D.image (joint M n p) := by
  intro x U hx z hz
  rw [a.formula] at hz
  obtain ⟨y,v,rfl⟩ := hz
  have t (i : ι) : ∃c∈MixedFlags.sections D.image (joint M n p) U.val,
      MixedFlags.read D.image x hx c=(f i).field x (y i) := by
    let C := PerversePeriods.canonical (Q i) 0
    have g := (f i).generated C D (MixedFlags.generated _ _ ((u i).joint _ C n p))
    obtain ⟨c,h,k⟩ := g x U hx _ ⟨y i,v i,rfl⟩
    refine ⟨c,MixedFlags.shift _ _ _ ?_ h,k⟩
    rintro w _ ⟨v,⟨h,l⟩,rfl⟩
    exact ⟨(a.maps i w).weight n h,(a.maps i w).hodge p l⟩
  choose c j h using t
  refine ⟨∑i,c i,Submodule.sum_mem _ (fun i _ => j i),?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => h i)

include b in
theorem Tests.weight (x : Point S) (k : ℤ) (t : V P x) :
    t∈(M x).W k ↔ ∀j,(g j).field x t∈(H j x).W k := by
  rw [(MixedProducts.pull (right g x) (b.gives x) (fun i => b.maps i x) k).1,Submodule.mem_iInf]
  rfl

include b in
theorem Tests.hodge (x : Point S) (k : ℤ) (t : V P x) :
    t∈(M x).F k ↔ ∀j,(g j).field x t∈(H j x).F k := by
  rw [(MixedProducts.pull (right g x) (b.gives x) (fun i => b.maps i x) k).2,Submodule.mem_iInf]
  rfl

include b w in
theorem Tests.parallel (k : ℤ) : Parallel (W M k) := by
  intro x t h
  have p (i : κ) : ∀ᶠ y in 𝓝 x, (g i).field y (t y)∈(H i y).W k ↔ (g i).field x (t x)∈(H i x).W k :=
    (w i).parallel k x _ ((g i).germs t h)
  filter_upwards [eventually_all.mpr p] with y q
  exact (b.weight y k (t y)).trans ((forall_congr' q).trans (b.weight x k (t x)).symm)

include b w in
theorem Tests.effective (x : Point S) : Effective (M x) :=
  MixedProducts.effective (right g x) (fun i => b.maps i x) (b.gives x) (fun i => (w i).effective x)


end SharpPeriods.SaitoDiagrams
