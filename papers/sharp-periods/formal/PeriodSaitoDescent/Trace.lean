module

public import PeriodSaitoDescent.Agreement

@[expose] public section

/-!
# Proper étale descent constructs the intrinsic system without assuming a comparison downstairs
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


variable {C M N} (h : Maps C M N)
open HodgeWeights (Flag)

theorem equal (g : Surjective (along i)) {H K : Flag P} {B : Flag Q}
    (u : Agrees C H B) (v : Agrees C K B) : H=K := by
  funext x
  obtain ⟨y,rfl⟩ := g x
  apply le_antisymm
  · intro w hw
    obtain ⟨z,rfl⟩ := (base C y).surjective w
    exact ((u y).ge.trans (v y).le) hw
  intro w hw
  obtain ⟨z,rfl⟩ := (base C y).surjective w
  exact ((v y).ge.trans (u y).le) hw

namespace Maps
variable [Etale i.left] [IsProper i.left] (g : Function.Surjective i.left) (r : MixedInverseImage.Rational C)
include h g r
theorem trace (w : Admissible N a l) : Admissible M a l := by
  obtain ⟨U,k,t⟩ := w
  let E := PerversePeriods.canonical Q 0
  let R := BoundaryTrace.mixed C U g r (h.invariant k)
  have u {d} (D : PerversePeriods.Realization P d) : BoundaryTrace.Result C U D E R :=
    BoundaryTrace.result C U D E g r (h.invariant k) (t _ E).1
  have s := u (PerversePeriods.canonical P 0)
  have a' := s.correspondence
  unfold Matches at a'
  rw [k.1,k.2.1] at a'
  have e := BoundaryDescent.onto i g
  refine ⟨R,⟨funext fun j => equal e (a'.2 j) (h.steps _).1,funext fun j => equal e (a'.1 j) (h.steps _).2,
    s.degrees.2.trans k.2.2.1,s.degrees.1.trans k.2.2.2⟩,?_⟩
  exact fun _ D => ⟨(u D).accepted,(u D).tests.mpr (t _ E).2⟩
end Maps

end SharpPeriods.SaitoDescent
