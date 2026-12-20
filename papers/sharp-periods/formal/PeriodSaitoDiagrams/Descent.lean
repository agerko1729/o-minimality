module

public import PeriodSaitoDiagrams.Derivatives

@[expose] public section

/-!
# Descent of the ordinary variation from jointly generating Betti comparisons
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

open DeligneStrata (Variation)
include a
theorem covers (p : ℤ) : Generators.Covers f (fun i => F (N i) p) (F M p) :=
  fun x => congrFun (a.induced x).2 p

include u in
theorem ordinary (t : W M n=⊤) : Ordinary M := by
  refine ⟨a.effective u,a.parallel u,?_,fun _ => a.algebraic u⟩
  intro s D
  have e (p) : HodgeFlags.Step D.image (F M p) := by
    simpa only [joint,t,top_inf_eq] using a.algebraic u D n p
  have w (p) : F M (p+1)≤F M p := fun x => (M x).down (by omega)
  refine ⟨w,e,fun p => Generators.transverse f D _ _ _ _ (a.covers (p+1)) (a.covers p) ?_ (e _) (e _) (w p)⟩
  intro i
  have v := (u i).hodge _ (PerversePeriods.canonical (Q i) 0)
  exact ⟨v.step _,v.step _,v.transverse _⟩

theorem variation (h : ∀j,Variation (N j)) (c : ∀j,(Q j).degree≤P.degree) : Variation M := by
  have w (i) : Ordinary (N i) := ⟨(h i).effective,
    fun n => ((h i).accepted _ (PerversePeriods.canonical (Q i) 0) 0 (fun _ => n) monotone_const).parallel 0,
    fun s D => ((h i).accepted s D 0 (fun _ => 0) monotone_const).filtered,
    fun s D n p => ((h i).joint s D n p).1⟩
  have e : W M P.degree=⊤ := a.top _ fun i x =>
    top_unique (((h i).top x).ge.trans ((N i x).up (Nat.cast_le.mpr (c i))))
  have v := a.ordinary w _ e
  refine ⟨v.effective,congrFun e,?_,fun _ D _ k m => SaitoPolarizations.conditions v D k m⟩
  intro s D n p
  refine ⟨v.joint s D n p,Generators.transverse f D _ _ _ _ (fun x => a.formula x n p)
    (fun x => a.formula x n (p-1)) ?_ (v.joint _ D n p) (v.joint _ D n (p-1))
    (fun x => inf_le_inf_left _ ((M x).down (by omega)))⟩
  intro i
  have t := (h i).joint _ (PerversePeriods.canonical (Q i) 0) n
  exact ⟨(t _).1,(t _).1,(t _).2⟩
end Lifts


end SharpPeriods.SaitoDiagrams
