module

public import PeriodSaitoDiagrams.Transverse
public import PeriodSaitoPreimages

@[expose] public section

/-!
# Reconstructing the transverse variation from a jointly injective comparison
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

namespace Tests
variable {s : ℤ} (D : PerversePeriods.Realization P s) (n p : ℤ)

include b
theorem part (x : Point S) (z : V P x) :
    z∈joint M n p x ↔ ∀j,(g j).field x z∈joint (H j) n p x :=
  ⟨fun h j => ⟨(b.weight x n z).mp h.1 j,(b.hodge x p z).mp h.2 j⟩,
    fun h => ⟨(b.weight x n z).mpr (fun j => (h j).1),(b.hodge x p z).mpr (fun j => (h j).2)⟩⟩

include w in
theorem algebraic : HodgeFlags.Step D.image (joint M n p) := by
  have r : joint M n p=SaitoPreimages.parts g Finset.univ H n p := by
    funext x;ext z
    rw [b.part,SaitoPreimages.parts,SaitoPreimages.mem]
    simp
  rw [r];exact SaitoPreimages.algebraic g b.maps w _ D n p

theorem top (a : ∀j x,(H j x).W n=⊤) : W M n=⊤ := by
  funext x
  apply top_unique
  intro z _
  exact (b.weight x n z).mpr fun j => by rw [a];trivial

theorem span (a : ∀j,Span (H j) d l) : Span M d l := by
  refine ⟨fun x => ?_,congrFun (b.top _ (fun j => (a j).2))⟩
  rw [(MixedProducts.pull (right g x) (b.gives x) (fun i => b.maps i x) _).1]
  simp only [(a _).1,Submodule.comap_bot]
  exact b.gives x

include w in
theorem ordinary (t : W M n=⊤) : Ordinary M := by
  refine ⟨b.effective w,b.parallel w,?_,fun _ => b.algebraic w⟩
  intro s D
  have e (p) : HodgeFlags.Step D.image (F M p) := by
    simpa only [joint,t,top_inf_eq] using b.algebraic w D n p
  have a (p) : F M (p+1)≤F M p := fun x => (M x).down (by omega)
  refine ⟨a,e,fun p => transverse g D _ _ (fun j => F (H j) (p+1)) (fun j => F (H j) p) (e _) (e _) (a p)
    (fun x z => (b.hodge x _ z).mp) (fun x z => (b.hodge x _ z).mpr) ?_⟩
  intro i
  have v := (w i).hodge _ (PerversePeriods.canonical (R i) 0)
  exact ⟨v.step _,v.step _,v.transverse _⟩
end Tests


end SharpPeriods.SaitoDiagrams
