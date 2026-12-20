module

public import PeriodRelativeBettiZero.Components

@[expose] public section

/-!
# Maps of pairs preserve surviving vertex classes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Zero

open scoped BigOperators

open CategoryTheory HomologicalComplex Opposite Set Cycles.Transport
open scoped Simplicial Classical

variable {P Q : SSetPair.{0}} (f : P ⟶ Q) (R : Type) [CommRing R]

abbrev chains := SSetPair.chainComplexMap f (Relative.base R)
abbrev mapping := (homologyMap (chains f R) 0).hom
abbrev vertexMap : vertex P → vertex Q := f.hom.right.app (op ⦋0⦌)

theorem send (x : vertex P) : mapping f R (point P R x) = point Q R (vertexMap f x) := by
  have hp : Relative.generator P R 0 x ≫ (chains f R).f 0 =
      Relative.generator Q R 0 (vertexMap f x) := by
    have he : (SSet.chainComplexMap f.hom.right (Relative.base R)).f 0 ≫ Relative.project Q R 0 =
        Relative.project P R 0 ≫ (chains f R).f 0 := HomologicalComplex.congr_hom (proj_natural _ f) 0
    unfold Relative.generator
    rw [Category.assoc,← he,← Category.assoc,SSet.ι_chainComplexMap_f]
  let m := (shortComplexFunctor _ _ 0).map (chains f R)
  let u := close P R (spot P R 0 x)
  have he : Kronecker.mapped m u = close Q R (spot Q R 0 (vertexMap f x)) :=
    Subtype.ext (show (chains f R).f 0 (spot P R 0 x) = spot Q R 0 (vertexMap f x) from ConcreteCategory.congr_hom hp (1:R))
  exact (Kronecker.class_map m u).trans (congrArg (Kronecker.cls _) he)

theorem some_vertex (x : Free P) : ∃ v, basis P R x = point P R v := by
  rw [basis_eq]
  obtain ⟨v,hv⟩ := Quot.exists_rep x.val
  exact ⟨v,congrArg (represent P R) hv.symm⟩

theorem free_vertex (v : vertex P) (h : point P R v ≠ 0) : ∃ x, basis P R x = point P R v := by
  have hv : component P v ∉ boundary P := fun e => h (marked_zero P R e)
  exact ⟨⟨_,hv⟩,basis_eq P R _⟩

theorem send_basis [Nontrivial R] (h : Function.Injective (mapping f R)) (i : Free P) :
    ∃ j, mapping f R (basis P R i) = basis Q R j := by
  have hn : mapping f R (basis P R i) ≠ 0 :=
    fun e => (basis P R).ne_zero i (h (e.trans (map_zero _).symm))
  obtain ⟨v,hv⟩ := some_vertex R i
  rw [hv,send] at hn ⊢
  obtain ⟨j,hj⟩ := free_vertex R _ hn
  exact ⟨j,hj.symm⟩

variable (T : TopPair.{0})

abbrev indices := Free (singularPair T)
abbrev generators : Module.Basis (indices T) ℂ (H T 0) := basis (singularPair T) ℂ
abbrev integers : Module.Basis (indices T) ℤ (HZ T 0) := basis (singularPair T) ℤ

theorem finite_indices [Module.Finite ℤ (HZ T 0)] : Finite (indices T) :=
  Module.Finite.finite_basis (integers T)

theorem inc_point (v : vertex (singularPair T)) :
    inc T 0 (point (singularPair T) ℤ v) = point (singularPair T) ℂ v := by
  let x := close (singularPair T) ℤ (spot (singularPair T) ℤ 0 v)
  have he : Scalar.liftCycle ℂ T 0 x = close (singularPair T) ℂ (spot (singularPair T) ℂ 0 v) :=
    Subtype.ext (Scalar.singular_generator ℂ 0 T v)
  exact (Scalar.inc_cls ℂ T 0 x).trans (congrArg (Kronecker.cls _) he)

theorem inc_basis (i : indices T) : inc T 0 (integers T i) = generators T i := by
  have h (a : Component (singularPair T)) :
      inc T 0 (represent (singularPair T) ℤ a) = represent (singularPair T) ℂ a :=
    Quot.inductionOn a (inc_point T)
  exact (congrArg (inc T 0) (basis_eq (singularPair T) ℤ i)).trans
    ((h i.val).trans (basis_eq (singularPair T) ℂ i).symm)

end SharpPeriods.RelativeBetti.Zero
