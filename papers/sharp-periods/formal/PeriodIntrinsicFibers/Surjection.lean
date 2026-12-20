module

public import PeriodIntrinsicFibers.Graphs

@[expose] public section

/-!
# Canonical systems on a smooth stable base descend along proper étale surjections
-/

noncomputable section

namespace SharpPeriods.IntrinsicFibers

open Set Function CategoryTheory AlgebraicGeometry
open GeometricPeriods (Pair)
open Schemes (Space along Point)
open DeligneTerms (Pure)
open DeligneMarked (Mark arrow mixed)
open DeligneStrata (Structure Variation)
open DeligneGeometry (Mixed)
open Cycles.Transport (pair pair_ext ofHomeomorph)
open RelativeBetti (pull lattice)
open scoped Schemes Classical Topology
set_option autoImplicit false
variable {S T X Y Z : Space} {A : Mark X} {B : Mark Y} {k : ℕ}

open DeligneRelativeCup (marks)
variable [Smooth S.hom] (P : Pair S)

theorem pin {M N : Structure P} (m : System P M) (n : System P N) : M=N :=
  funext fun x => (unique ⟨(m x).choose⟩).unique (m x) (n x)

theorem Good.get {M : Structure P} (j : Good P) (m : System P M) :
    DeligneSystems.Admissible M (start P.degree) (length P.degree) := by
  obtain ⟨N,n,t⟩ := j
  exact pin P n m ▸ t

variable [Smooth T.hom] (g : T ⟶ S) [LocallyOfFiniteType (Schemes.pull P.p g).hom]
  [CompactSpace (Schemes.pull P.p g).left] (h : MixedInverseImage.Stable P g)
local notation "Q" => MixedInverseImage.change P g h
local notation "C" => MixedInverseImage.matching P g h

theorem down (t : Good Q) (x : Point T) : Nonempty (Chart (X:=Schemes.fiber P.p (along g x)) (marks P (along g x))) := by
  obtain ⟨_,a,_⟩ := t
  let e := Schemes.Canonical.iso P.p g x
  have s (y) : y∈marks P (along g x) ↔ along e.inv y∈marks Q x := by
    have j := Schemes.Canonical.relative P.p P.i g x (along e.inv y)
    change _ ↔ (y ≫ e.inv) ≫ e.hom ∈ marks P (along g x) at j
    rw [Category.assoc,e.inv_hom_id,Category.comp_id] at j
    exact j.symm
  exact ⟨shift e.symm s (a x).choose⟩

theorem trace [IsProper g.left] [Etale g.left] (v : Function.Surjective g.left)
    (f : Function.Surjective (along g)) (t : Good Q) : Good P := by
  have c : Has P := by
    intro x
    obtain ⟨y,rfl⟩ := f x
    exact down P g h t y
  obtain ⟨M,m,_⟩ := existence P c
  obtain ⟨N,n,b⟩ := t
  exact ⟨M,m,(compatible P g h m n).trace v (MixedInverseImage.canonical P g h 0 0).1.rational b⟩


end SharpPeriods.IntrinsicFibers
