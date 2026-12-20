module

public import PeriodDeligneSystems
public import PeriodBoundaryTrace

@[expose] public section

/-!
# Mixed morphisms between geometric Betti stalks determine both pulled-back flags
-/

noncomputable section

namespace SharpPeriods.SaitoDescent

open Set Function AlgebraicGeometry CategoryTheory
open GeometricPeriods (Pair)
open Schemes (Space Point along)
open DeligneStrata (Structure W F Variation)
open DeligneSystems (index weights Identifies Realized Admissible)
open BoundaryMaps (Agrees Matches)
open MixedInverseImage (base)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {S T : Space} [Smooth S.hom] [Smooth T.hom] {P : Pair S} {Q : Pair T}
  {i : T ⟶ S} (C : GeometricComparison.Compatible P Q i)
  (M : Structure P) (N : Structure Q) {a l : ℕ}


def Maps := ∀ x,(M (along i x)).Maps (N x) (base C x).symm.toLinearMap
variable {C M N} (h : Maps C M N)
namespace Maps
include h
theorem steps (p : ℤ) : Agrees C (W M p) (W N p) ∧ Agrees C (F M p) (F N p) := by
  have t x := (h x).identifies (base C x).symm.surjective p
  exact ⟨fun x => (t x).2.symm.trans (Submodule.comap_equiv_eq_map_symm _ _).symm,
    fun x => (t x).1.symm.trans (Submodule.comap_equiv_eq_map_symm _ _).symm⟩

theorem flags {R : MixedFlags.System P l (index a)} {U : MixedFlags.System Q l (index a)}
    (k : Identifies M a l R) (w : Identifies N a l U) : Matches C R U := by
  unfold Matches
  rw [k.1,w.1,k.2.1,w.2.1]
  exact ⟨fun p => (h.steps p).2,fun j => (h.steps _).1⟩

theorem invariant {U : MixedFlags.System Q l (index a)} (w : Identifies N a l U) :
    BoundaryDescent.Invariant C U := by
  refine ⟨fun j => ?_,fun p => ?_⟩
  · rw [w.1];exact BoundaryDescent.constant C (h.steps _).1
  rw [w.2.1];exact BoundaryDescent.constant C (h.steps p).2

theorem dense [LocallyOfFiniteType i.left] (t : Dense (interior (range i.left)))
    (r : Realized M a l) (w : Admissible N a l) : Admissible M a l := by
  obtain ⟨R,k,u⟩ := r
  obtain ⟨A,s,v⟩ := w
  obtain ⟨g,j⟩ := v _ (PerversePeriods.canonical Q 0)
  exact ⟨R,k,fun _ D => ⟨u _ D,(BoundaryMaps.descends C (u _ D) g (h.flags k s) t).2.2.mpr j⟩⟩
end Maps

end SharpPeriods.SaitoDescent
