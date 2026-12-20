module

public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.RingHom.Etale

@[expose] public section

/-!
# Exact differential coordinates on a smooth algebra are étale
-/

namespace SharpPeriods.SpecializationEtale

open KaehlerDifferential Function

set_option autoImplicit false

noncomputable section

/-!
## Characterizing formal étaleness over smooth coordinates
-/

section Jacobi

variable (k A B : Type) [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]

/-- Apply Jacobi–Zariski at H₁ and at the differentials. -/
theorem formally_etale [Algebra.FormallySmooth k B]
    (h : Bijective (mapBaseChange k A B)) : Algebra.FormallyEtale A B where
  subsingleton_kaehlerDifferential := by
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y,rfl⟩ := map_surjective k A B x
    exact (exact_mapBaseChange_map k A B _).mpr (h.2 y)
  subsingleton_h1Cotangent := by
    apply subsingleton_of_forall_eq 0
    intro x
    have hd : Algebra.H1Cotangent.δ k A B x = 0 := by
      apply h.1
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange k A B _).mpr ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := (Algebra.H1Cotangent.exact_map_δ k A B _).mp hd
    rw [Subsingleton.elim y 0,map_zero]

variable {k A B} {ι : Type} [DecidableEq ι] (u : ι → A) (a : Module.Basis ι A (KaehlerDifferential k A))
  (ha : ∀ i, a i = D k A (u i))

include ha in
omit [DecidableEq ι] in
theorem coordinate_map (i : ι) :
    mapBaseChange k A B (a.baseChange B i) = D k B (algebraMap A B (u i)) := by
  rw [Module.Basis.baseChange_apply,ha,mapBaseChange_tmul,one_smul,map_D]

include ha in
theorem bijective (d : ι → Derivation k B B)
    (hd : ∀ i j, d i (algebraMap A B (u j)) = if i=j then 1 else 0)
    (hs : Submodule.span B (Set.range fun j => D k B (algebraMap A B (u j))) = ⊤) :
    Bijective (mapBaseChange k A B) := by
  let e := a.baseChange B
  have he (i : ι) : (d i).liftKaehlerDifferential.comp (mapBaseChange k A B) = e.coord i := by
    apply e.ext
    intro j
    rw [LinearMap.comp_apply,coordinate_map u a ha,Derivation.liftKaehlerDifferential_comp_D,hd,
      Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
    simp only [eq_comm (a := j)]
  constructor
  · intro x y h
    apply e.repr.injective
    ext i
    change e.coord i x = e.coord i y
    rw [← he,LinearMap.comp_apply,LinearMap.comp_apply,h]
  · apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hs,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨_,coordinate_map u a ha i⟩

end Jacobi

/-!
## Exact differential coordinates on a smooth algebra are étale
-/

section Coframe

variable {k B : Type} [Field k] [CommRing B] [Algebra k B] [Algebra.Smooth k B]
  {ι : Type} [Finite ι] [DecidableEq ι] (t : ι → B) (d : ι → Derivation k B B)

theorem etale (hd : ∀ i j, d i (t j) = if i=j then 1 else 0)
    (hs : Submodule.span B (Set.range fun j => D k B (t j)) = ⊤) :
    (MvPolynomial.aeval t : MvPolynomial ι k →ₐ[k] B).toRingHom.Etale := by
  let A := MvPolynomial ι k
  let f : A →ₐ[k] B := MvPolynomial.aeval t
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun a => (f.commutes a).symm
  have : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType k A B
  have : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hu (i : ι) : algebraMap A B (MvPolynomial.X i) = t i := MvPolynomial.aeval_X _ _
  have he : Bijective (mapBaseChange k A B) := by
    refine bijective MvPolynomial.X (mvPolynomialBasis k ι) (mvPolynomialBasis_apply k ι) d ?_ ?_
    · simpa only [hu] using hd
    · simpa only [hu] using hs
  change Algebra.Etale A B
  exact ⟨formally_etale k A B he,inferInstance⟩

end Coframe

end
end SharpPeriods.SpecializationEtale
