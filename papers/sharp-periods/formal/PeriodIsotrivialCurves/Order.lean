module

public import PeriodIntrinsicFibers
public import PeriodOrderedMarks

@[expose] public section

/-!
# The split marked family is a relative union of disjoint graphs
-/

noncomputable section

namespace SharpPeriods.IsotrivialCurves

open Set Function CategoryTheory AlgebraicGeometry
open Schemes (Space Point along origin pull pr₁ pr₂ pullMap join fiber)
open IntrinsicFibers (Product condition Good start length System)
open GeometricPeriods (Pair)
open OrderedMarks (Splitting)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {X L S T Z : Space} {n : ℕ}

variable {p : L ⟶ S} (d : Product p X) (i : Z ⟶ L) (B : Splitting (i ≫ p) n)
local notation "p'" => pr₂ p B.g
local notation "i'" => pullMap p B.g i
abbrev b (j : Fin n) := B.m j ≫ i ≫ d.coord

theorem distinct [IsClosedImmersion i.left] : ProjectiveMotion.Distinct (b d i B) := by
  intro x j k h
  apply OrderedMarks.Splitting.distinct (i ≫ p) B x
  apply Over.OverMorphism.ext
  apply (cancel_mono i.left).mp
  suffices v : along (B.m j) x ≫ i=along (B.m k) x ≫ i from congrArg Over.Hom.left v
  apply d.ext
  · change ((x ≫ B.m j) ≫ i) ≫ p=((x ≫ B.m k) ≫ i) ≫ p
    simp only [Category.assoc,B.first]
  simpa only [along,Category.assoc,b] using h

theorem incidence : (d.pull B.g).Above i' (b d i B) := by
  intro y
  have f (z : Point (pull (i ≫ p) B.g)) : along p' (along i' z)=along (pr₂ (i ≫ p) B.g) z := by
    change (z ≫ _) ≫ _=z ≫ _
    rw [Category.assoc,Schemes.pullMap_snd]
  have a : (d.pull B.g).coord=pr₁ p B.g ≫ d.coord := d.up_target B.g
  have g (z : Point (pull (i ≫ p) B.g)) :
      along (d.pull B.g).coord (along i' z)=along (i ≫ d.coord) (along (pr₁ (i ≫ p) B.g) z) := by
    change (z ≫ _) ≫ _=(z ≫ _) ≫ _
    rw [Category.assoc,a,←Category.assoc i',Schemes.pullMap_fst]
    simp only [Category.assoc]
  constructor
  · rintro ⟨z,rfl⟩
    rw [f,g]
    have c : along (i ≫ p) (along (pr₁ (i ≫ p) B.g) z)=along B.g (along (pr₂ (i ≫ p) B.g) z) := by
      simp only [along,Category.assoc,condition]
    obtain ⟨j,t,_⟩ := B.full _ _ c
    exact ⟨j,(Category.assoc _ _ _).symm.trans (congrArg (along (i ≫ d.coord)) t)⟩
  rintro ⟨j,h⟩
  let x := along p' y
  let z := join (i ≫ p) B.g (along (B.m j) x) x ((Category.assoc _ _ _).trans (congrArg _ (B.first j)))
  have s : along (pr₂ (i ≫ p) B.g) z=x := Schemes.join_snd _ _ _ _ _
  have r : along (pr₁ (i ≫ p) B.g) z=along (B.m j) x := Schemes.join_fst _ _ _ _ _
  refine ⟨z,(d.pull B.g).ext ((f z).trans s) ?_⟩
  change along (d.pull B.g).coord (along i' z)=_
  rw [g,r]
  exact (Category.assoc _ _ _).trans h


end SharpPeriods.IsotrivialCurves
