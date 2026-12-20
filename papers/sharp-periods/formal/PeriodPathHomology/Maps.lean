module

public import PeriodPathHomology.Generate

@[expose] public section

/-!
# Functoriality on paths and periods under a map of pairs
-/

noncomputable section

namespace SharpPeriods.PathHomology

open Set Function CategoryTheory Opposite Convexity unitInterval
open Cycles.Transport (singularPair singularPairs)
open Cycles.Chains (Delta Simp)
open PathCocycles (Arc side param time)
open RelativeBetti
open scoped Simplicial
set_option autoImplicit false

variable (T : TopPair.{0}) (R : Type) [CommRing R]


open HomologicalComplex
variable {T} {U : TopPair.{0}} (f : T ⟶ U)

abbrev image (p : Arc T.right) : Arc U.right := f.hom.right.hom.comp p
abbrev chains := (RelativeBetti.chainFunctor R).map f
abbrev push := (homologyMap (chains R f) 1).hom

theorem square (x : T.left) : f.hom.right (T.hom x)=U.hom (f.hom.left x) :=
  ConcreteCategory.congr_hom f.hom.w.symm x

theorem marks : MapsTo f.hom.right (marked T) (marked U) :=
  fun _ ⟨t,ht⟩ => ⟨f.hom.left t,(square f t).symm.trans (congrArg _ ht)⟩

theorem Returns.image {p : Arc T.right} (q : Returns T p) : Returns U (image f p) :=
  q.imp (fun h => congrArg f.hom.right h) (fun h => ⟨marks f h.1,marks f h.2⟩)

theorem map_arc (p : Arc T.right) : (chains R f).f 1 (arc T R p)=arc U R (image f p) := by
  let g : singularPair T ⟶ singularPair U := singularPairs.map f
  let x := (edges T).symm p
  have eq : Relative.generator (singularPair T) R 1 x ≫ (Zero.chains g R).f 1 =
      Relative.generator (singularPair U) R 1 (g.hom.right.app (op ⦋1⦌) x) := by
    have he : (SSet.chainComplexMap g.hom.right (Relative.base R)).f 1 ≫ Relative.project _ R 1 =
        Relative.project _ R 1 ≫ (Zero.chains g R).f 1 :=
      HomologicalComplex.congr_hom (proj_natural _ g) 1
    unfold Relative.generator
    rw [Category.assoc,← he,← Category.assoc,SSet.ι_chainComplexMap_f]
  exact ConcreteCategory.congr_hom eq (1:R)

theorem map_path (p : Arc T.right) (q : Returns T p) :
    push R f (path T R p q)=path U R (image f p) (q.image f) := by
  let g := (shortComplexFunctor _ _ 1).map (chains R f)
  have he : Kronecker.mapped g (cycle T R p q)=cycle U R (image f p) (q.image f) :=
    Subtype.ext (map_arc R f p)
  exact (Kronecker.class_map g _).trans (congrArg (cls U R) he)


end SharpPeriods.PathHomology
