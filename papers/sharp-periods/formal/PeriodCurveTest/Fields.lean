module

public import PeriodCurveTest.Trait
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

/-!
# A finite algebraic curve field containing all required conjugates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open IntermediateField
open scoped Classical

section Generation

variable {k H Ω : Type} [Field k] [Field H] [Field Ω] [Algebra k H]
  (f : H →+* Ω) (U : Subfield Ω)

theorem simple_mem (h : ∀ c : k, f (algebraMap k H c) ∈ U) {x : H} (hx : f x ∈ U)
    (y : adjoin k {x}) : f y ∈ U := by
  let Z := (U.comap f).toIntermediateField h
  exact (adjoin_simple_le_iff.mpr (show x ∈ Z from hx)) y.property

theorem field_generators [Algebra.EssFiniteType k H] :
    ∃ s : Finset Ω, ∀ U : Subfield Ω,
      (∀ c : k, f (algebraMap k H c) ∈ U) → (∀ x ∈ s, x ∈ U) → ∀ x, f x ∈ U := by
  obtain ⟨s,hs⟩ := fg_top_iff.mpr (inferInstance : Algebra.EssFiniteType k H)
  refine ⟨s.image f,fun U h hx x => ?_⟩
  let Z := (U.comap f).toIntermediateField h
  have he : adjoin k (s : Set H) ≤ Z := adjoin_le_iff.mpr fun v hv => hx _ (Finset.mem_image_of_mem f hv)
  exact he (by rw [hs];trivial)

end Generation

section Extension

variable {k H Ω c : Type} [Field k] [Field H] [Field Ω] [Field c]
  [Algebra k H] [Algebra H Ω] [Algebra c Ω] [Algebra.IsAlgebraic H Ω]
  (x : H) (ht : Module.Finite (adjoin k {x}) H)
  (hc : ∀ z : k, ∃ y : c, algebraMap c Ω y = algebraMap H Ω (algebraMap k H z))

include ht hc in
theorem algebraic_curve : Algebra.IsAlgebraic (adjoin c {algebraMap H Ω x}) Ω := by
  let A := adjoin k {x}
  let B := adjoin c {algebraMap H Ω x}
  have : IsScalarTower A H Ω := inferInstance
  have : Module.Finite A H := ht
  have : Algebra.IsAlgebraic A Ω := Algebra.IsAlgebraic.trans A H Ω
  have h (y : A) : algebraMap A Ω y ∈ B := by
    refine simple_mem (algebraMap H Ω) B.toSubfield ?_ (mem_adjoin_simple_self c _) y
    intro z
    obtain ⟨u,hu⟩ := hc z
    rw [← hu];exact B.algebraMap_mem _
  let : Algebra A B := ((algebraMap A Ω).codRestrict B.toSubfield h).toAlgebra
  let : IsScalarTower A B Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact Algebra.IsAlgebraic.tower_top (K := A) B

variable {G F J : Type} [Field G] [Field F] [Algebra G F] [Module.Finite G F] [Fintype J]
  (b : G →+* H) (f : J → F →+* Ω)
  (hf : ∀ j z, f j (algebraMap G F z) = algebraMap H Ω (b z))

include ht hc hf in
/-- Adjoin finitely many generators to the new rational function
field. No algebraic closure of the whole field is needed in the
resulting curve test. -/
theorem finite_curve :
    ∃ L : IntermediateField (adjoin c {algebraMap H Ω x}) Ω, Module.Finite (adjoin c {algebraMap H Ω x}) L ∧
      (∀ y : H, algebraMap H Ω y ∈ L) ∧ (∀ j y, f j y ∈ L) := by
  let A := adjoin k {x}
  let B := adjoin c {algebraMap H Ω x}
  have : Algebra.IsAlgebraic B Ω := algebraic_curve x ht hc
  have : Module.Finite A H := ht
  obtain ⟨s,hs⟩ := field_generators (k := A) (algebraMap H Ω)
  choose u hu using fun j => field_generators (k := G) (f j)
  let v := s ∪ Finset.univ.biUnion u
  let L := adjoin B (v : Set Ω)
  have hm (z) (hz : z ∈ v) : z ∈ L := subset_adjoin B _ hz
  have ha (y : H) : algebraMap H Ω y ∈ L := by
    refine hs L.toSubfield ?_ (fun z hz => hm z (Finset.mem_union_left _ hz)) y
    intro z
    have he : algebraMap H Ω (z:H) ∈ B := by
      refine simple_mem (algebraMap H Ω) B.toSubfield ?_ (mem_adjoin_simple_self c _) z
      intro w
      obtain ⟨p,hp⟩ := hc w
      rw [← hp];exact B.algebraMap_mem _
    exact L.algebraMap_mem ⟨_,he⟩
  refine ⟨L,finiteDimensional_adjoin (fun y _ => Algebra.IsIntegral.isIntegral y),ha,fun j y => ?_⟩
  refine hu j L.toSubfield (fun z => ?_) (fun z hz => ?_) y
  · rw [hf];exact ha _
  · exact hm z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hz⟩))

end Extension

section Restrict

variable {c Ω : Type} [Field c] [Field Ω] [Algebra c Ω] (z : Ω)
  (L : IntermediateField (adjoin c {z}) Ω) [Module.Finite (adjoin c {z}) L]

/-- Recover the rational function field as a subfield of the
finite extension itself. -/
theorem finite_inside (w : L) (h : (w:Ω) = z) : Module.Finite (adjoin c {w}) L := by
  let A := adjoin c {z}
  let B := adjoin c {w}
  let f := algebraMap A L
  have he (x : A) : f x ∈ B := by
    obtain ⟨a,b,hx⟩ := (mem_adjoin_simple_iff c _).mp x.property
    apply (mem_adjoin_simple_iff c _).mpr
    refine ⟨a,b,?_⟩
    let g : L →ₐ[c] Ω := { (algebraMap L Ω) with commutes' := fun _ => rfl }
    apply g.injective
    change g (f x) = g (Polynomial.aeval w a / Polynomial.aeval w b)
    rw [map_div₀,← Polynomial.aeval_algHom_apply g,← Polynomial.aeval_algHom_apply g,show g w = z from h]
    exact hx
  let : Algebra A B := (f.codRestrict B.toSubfield he).toAlgebra
  let : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact Module.Finite.of_restrictScalars_finite A B L

end Restrict

end SharpPeriods.CurveTest
