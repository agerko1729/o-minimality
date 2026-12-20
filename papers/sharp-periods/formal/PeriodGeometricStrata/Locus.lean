module

public import PeriodGeometricStrata.Graphs

@[expose] public section

/-!
# Semialgebraic parameter restrictions under algebraic base change
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricStrata

open scoped Schemes
open SharpPeriods.RelativeBetti.Geometric

variable {S : Schemes.Space}
open AlgebraicBundle SharpLN.LN SharpLN.Filtration Converse
variable {V : Schemes.Space} {k v : ℕ} (U : Locus.Domain S k) (f : V ⟶ S)

theorem value_pull (O : S.left.Opens) (a : Γ(S.left,O)) (x : Schemes.Point V) :
    value (f.left.app O a) x = value a (Schemes.along f x) := by
  by_cases hx : Schemes.origin (Schemes.along f x) ∈ O
  · have hy : Schemes.origin x ∈ f.left ⁻¹ᵁ O := hx
    simp only [value,dite_eq_left hx,dite_eq_left hy]
    let t := Schemes.origin x
    have h : f.left t ∈ O := hx
    have eq : S.left.presheaf.germ O (f.left t) h ≫ Scheme.stalkClosedPointTo (x.left ≫ f.left) =
        f.left.app O ≫ V.left.presheaf.germ (f.left ⁻¹ᵁ O) t hy ≫ Scheme.stalkClosedPointTo x.left := by
      rw [Scheme.stalkClosedPointTo_comp]
      exact f.left.germ_stalkMap_assoc _ _ h _
    exact (ConcreteCategory.congr_hom eq a).symm
  · have hy : Schemes.origin x ∉ f.left ⁻¹ᵁ O := hx
    simp only [value,dite_eq_right hx,dite_eq_right hy]

variable [QuasiCompact f.left]

def pullTest (T : Test S k) : Test V k where
  O := f.left ⁻¹ᵁ T.O
  compact := QuasiCompact.isCompact_preimage _ T.O.isOpen T.compact
  j := T.j
  u i := f.left.app T.O (T.u i)
  cut := T.cut
  semi := T.semi

theorem incidence (T : Test S k) :
    Locus.incidence (pullTest f T) = restrict (Locus.incidence T) f := by
  ext z
  have e : (pullTest f T).slot z.2 = T.slot (Schemes.along f z.2) :=
    funext fun i => value_pull f T.O (T.u i) z.2
  change (_ ∧ Bundle.related T.cut _ ((pullTest f T).slot _)) ↔ _
  rw [e]
  rfl

theorem semi (h : Locus.Semialgebraic U) : Locus.Semialgebraic (restrict U f) := by
  obtain ⟨J,rfl⟩ := h
  refine ⟨J.image (pullTest f),?_⟩
  ext z
  simp only [restrict,mem_ofPred_eq,mem_iUnion,Finset.mem_image]
  constructor
  · rintro ⟨T,hT,h⟩
    refine ⟨pullTest f T,⟨T,hT,rfl⟩,?_⟩
    rw [incidence]; exact h
  · rintro ⟨_,⟨T,hT,rfl⟩,h⟩
    rw [incidence] at h
    exact ⟨T,hT,h⟩

end SharpPeriods.GeometricStrata
