module

public import PeriodSaitoDiagrams.Flags

@[expose] public section

/-!
# The two filtrations and their algebraic intersections on jointly generated fibers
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

namespace Lifts
variable {s : ℤ} (D : PerversePeriods.Realization P s) (n p : ℤ)
open MixedProducts (mixed combine layers)

include a
theorem induced (x : Point S) :
    (M x).W=SaitoExact.push (combine (left f x)) (mixed (fun i => N i x)).W ∧
    (M x).F=SaitoExact.push (combine (left f x)) (mixed (fun i => N i x)).F :=
  SaitoPresentations.projected (MixedProducts.incoming _ (fun i => a.maps i x)) ((MixedProducts.onto _).mpr (a.gives x))

theorem top (h : ∀i x,(N i x).W n=⊤) : W M n=⊤ := by
  funext x
  change (M x).W n=⊤
  rw [(MixedProducts.push (left f x) (a.gives x) (fun i => a.maps i x) n).1]
  simp only [h,Submodule.map_top]
  exact a.gives x

theorem span (e : ∀i,Span (N i) d l) : Span M d l := by
  refine ⟨fun x => ?_,congrFun (a.top _ (fun j => (e j).2))⟩
  rw [(MixedProducts.push (left f x) (a.gives x) (fun i => a.maps i x) _).1]
  simp only [(e _).1,Submodule.map_bot,iSup_bot]

include u
theorem effective (x : Point S) : Effective (M x) := by
  constructor
  · rw [(MixedProducts.push (left f x) (a.gives x) (fun i => a.maps i x) _).1]
    simp only [((u _).effective x).negative,Submodule.map_bot,iSup_bot]
  rw [(MixedProducts.push (left f x) (a.gives x) (fun i => a.maps i x) _).2]
  simp only [((u _).effective x).zero,Submodule.map_top]
  exact a.gives x

theorem parallel : Parallel (W M n) := by
  apply BettiModel.parallel _ _ P.stable (RelativeBetti.contracts_scheme S).joins
  intro x y γ v
  let A := LinearEquiv.piCongrRight fun i => travel (P:=Q i) γ
  let B := travel (P:=P) γ
  have e (t) : (combine (left f y)) (A t)=B ((combine (left f x)) t) := by
    change ∑i,(f i).field y (travel γ (t i))=B (∑i,(f i).field x (t i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (f i).move γ _
  change B v∈(M y).W n ↔ v∈(M x).W n
  rw [(a.induced y).1,(a.induced x).1]
  constructor
  · rintro ⟨w,p,z⟩
    obtain ⟨t,rfl⟩ := A.surjective w
    exact ⟨t,fun i => (SaitoPolarizations.moves (u i) γ n _).mp (p i),B.injective ((e t).symm.trans z)⟩
  rintro ⟨t,p,rfl⟩
  exact ⟨A t,fun i => (SaitoPolarizations.moves (u i) γ n _).mpr (p i),e t⟩

theorem algebraic : HodgeFlags.Step D.image (joint M n p) := MixedFlags.algebraic _ _ (a.generated u D n p)
  (DeligneDescentFlags.constant D (a.parallel u) (fun x => (a.effective u x).negative) (a.generated u D) n p)
end Lifts


end SharpPeriods.SaitoDiagrams
