module

public import PeriodRelativeBetti.Homology
public import PeriodRelativeBetti.Contraction

@[expose] public section

/-!
# Homotopy invariance and finite generation on a contractible space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open Set CategoryTheory Cycles
open scoped Classical

namespace IntegralChains

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem FiniteType.homeo (h : FiniteType X) (e : X ≃ₜ Y) : FiniteType Y := by
  intro n
  let _ := h n
  let f : H X n ≃ₗ[ℤ] H Y n := ((singular n).mapIso (TopCat.isoOfHomeo e)).toLinearEquiv
  exact Module.Finite.equiv f

theorem small (X : Type) [TopologicalSpace X] [Subsingleton X] : FiniteType X := by
  intro n
  let _ : Subsingleton (Chains.Simp X n) := ⟨fun _ _ => ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩
  let _ : Module.Finite ℤ (closed X n) := inferInstance
  exact Module.Finite.of_surjective (cls X n) (onto n)

theorem retract_finite (f : TopCat.of X ⟶ TopCat.of Y) (g : TopCat.of Y ⟶ TopCat.of X)
    (h : TopCat.Homotopy (f ≫ g) (𝟙 _)) (hy : FiniteType Y) : FiniteType X := by
  intro n
  let _ := hy n
  let u : H Y n →ₗ[ℤ] H X n := ((singular n).map g).hom
  have he : (singular n).map f ≫ (singular n).map g = 𝟙 _ := by
    rw [← Functor.map_comp]
    exact (h.congr_homologyMap_singularChainComplexFunctor Z n).trans ((singular n).map_id _)
  exact Module.Finite.of_surjective u fun x => ⟨(singular n).map f x,ConcreteCategory.congr_hom he x⟩

theorem contractible {x : X} {U : Set X} (hx : x ∈ U) (K : Contraction x U) : FiniteType U := by
  let f := TopCat.ofHom (ContinuousMap.const (↥U) ())
  let g := TopCat.ofHom (ContinuousMap.const Unit (⟨x,hx⟩ : U))
  let h : TopCat.Homotopy (f ≫ g) (𝟙 _) := {
    toFun := fun z => ⟨K.path z,K.within z.1 z.2⟩
    continuous_toFun := K.path.continuous.subtype_mk _
    map_zero_left := fun z => Subtype.ext (K.start z)
    map_one_left := fun z => Subtype.ext (K.finish z) }
  exact retract_finite f g h (small Unit)

theorem empty (X : Type) [TopologicalSpace X] : FiniteType (∅ : Set X) := small _

end IntegralChains

end SharpPeriods.RelativeBetti
