module

public import PeriodGeometricIntegrals.Piece
public import PeriodGeometricGlobal

@[expose] public section

/-!
# Geometric scalar periods and semialgebraic integrals define the same sets
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.GeometricIntegrals

open CategoryTheory
open SharpLN.LN SharpLN.Filtration Converse GeometricScalar
open LocalPeriods.LocalClass

theorem included (L : Assignment) : Included GeometricScalar.periods L ↔ Integrals L := by
  constructor
  · intro h
    exact (period_language id L).1 (((period_language id _).2 GeometricScalar.scope.2.integrals).trans h)
  intro hL
  refine of_atoms fun _ _ _ _ h => ?_
  cases h.2.2 with
  | scalar D hD W a f hb =>
    obtain ⟨M,e,h⟩ := decompose W D a f hb hD
    let A := fun C : RelativeBetti.Geometric.Piece (Schemes.affine (AlgebraicBundle.Op.ring W.U)) =>
      part W (C.enter ≫ enter W)
    have union_eq : W.Y = ⋃ U ∈ M.pieces.image A, id U := by
      rw [e]
      ext x
      simp only [mem_iUnion,Finset.mem_image,id_eq]
      constructor
      · rintro ⟨C,hC,hx⟩; exact ⟨A C,⟨C,hC,rfl⟩,hx⟩
      · rintro ⟨_,⟨C,hC,rfl⟩,hx⟩; exact ⟨C,hC,hx⟩
    rw [union_eq]
    apply graph_union
    intro U hU
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨_,_,T,hT,he⟩ := h C hC
    change Def L (Cycles.mapGraph (part W (C.enter ≫ enter W)) (scalar ∘ f))
    rw [← he]
    exact hT.definable hL

theorem minimal (d : ℤ) (L : Assignment) : Included (GeometricGlobal.language d) L ↔ Integrals L := by
  rw [GeometricGlobal.eq_scalar,included]

theorem intrinsic (d : ℤ) (J : ℕ → ℕ) (n : ℕ) (X : Set (RealSpace n)) :
    Def (GeometricGlobal.language d) X ↔ Def (Generated J) X := by
  have h : Integrals (GeometricGlobal.language d) :=
    (minimal d _).1 (fun _ _ hx => hx)
  exact ⟨(minimal d _).2 (LocalPeriods.LocalClass.scope J).2.integrals n X,(period_language J _).2 h n X⟩

theorem projective (d : ℤ) (J : ℕ → ℕ) (n : ℕ) (X : Set (RealSpace n)) :
    Def (GeometricGlobal.language d) X ↔ Def (Realized.Projective J) X :=
  (intrinsic d J n X).trans (LocalPeriods.LocalClass.same_projective J J n X)

end SharpPeriods.GeometricIntegrals
