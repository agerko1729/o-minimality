module

public import PeriodSaitoDescent.Trace

@[expose] public section

/-!
# Descent of intrinsic boundary comparison from a dense family or a proper étale cover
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


def Above (a l : ℕ) (x : S.left) := ∃ (T : Space) (_ : Smooth T.hom)
    (Q : Pair T) (i : T ⟶ S) (_ : LocallyOfFiniteType i.left) (C : GeometricComparison.Compatible P Q i)
    (N : Structure Q), x∈range i.left ∧ Maps C M N ∧ Admissible N a l

theorem many {H : Set S.left} (u : IsOpen H) (v : Dense H) (w : ∀x∈H,Above M a l x)
    (r : Realized M a l) : Admissible M a l := by
  obtain ⟨R,s,h⟩ := r
  let B : Set (BoundaryMaps.Source R) := {b | BoundaryMixed.Both b.S b.E}
  have j (x) (hx : x∈H) : ∃ b∈B,x∈range b.map.left := by
    obtain ⟨T,_,Q,i,_,C,N,g,t,L,k,p⟩ := w x hx
    let E := PerversePeriods.canonical Q 0
    exact ⟨⟨T,i,Q,0,E,L,C,(p _ E).1,t.flags s k⟩,(p _ E).2,g⟩
  exact ⟨R,s,fun _ D => ⟨h _ D,(BoundaryMaps.criterion (h _ D) B H u v j).2.2.mpr (fun _ a => a)⟩⟩

structure Claims : Prop where
  dense : ∀ {S : Space} [Smooth S.hom] {P : Pair S} (M : Structure P) {a l : ℕ}
    {H : Set S.left},IsOpen H → Dense H → (∀x∈H,Above M a l x) → Realized M a l → Admissible M a l
  trace : ∀ {S T : Space} [Smooth S.hom] [Smooth T.hom] {P : Pair S} {Q : Pair T}
    {i : T ⟶ S} {C : GeometricComparison.Compatible P Q i} {M : Structure P} {N : Structure Q}
    {a l : ℕ},Maps C M N → [Etale i.left] → [IsProper i.left] →
    Function.Surjective i.left → MixedInverseImage.Rational C → Admissible N a l → Admissible M a l

theorem verified : Claims := ⟨@many,@Maps.trace⟩

end SharpPeriods.SaitoDescent
