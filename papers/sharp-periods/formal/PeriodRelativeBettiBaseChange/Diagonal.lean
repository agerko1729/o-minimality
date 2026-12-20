module

public import PeriodSchemes.Pullback
public import PeriodSchemes.Closed

@[expose] public section

/-!
# Separated morphisms have closed analytic diagonal
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes Set Topology
open scoped Schemes AffineRings

variable {X S : Space} (p : X ⟶ S)

def diag : X ⟶ Schemes.pull p p := join _ _ (𝟙 X) (𝟙 X) rfl

theorem diag_apply (x : Point X) : ((pullHomeo p p) (along (diag p) x)).val = (x,x) := by
  change ((x ≫ diag p) ≫ pr₁ p p,(x ≫ diag p) ≫ pr₂ p p) = _
  simp only [Category.assoc,diag,join_fst,join_snd,Category.comp_id]

theorem separated [IsSeparated p.left] [T2Space (Point S)] : T2Space (Point X) := by
  let _ : IsClosedImmersion (diag p).left := inferInstanceAs (IsClosedImmersion (pullback.diagonal p.left))
  have h : IsClosed {v : Point X × Point X | along p v.1 = along p v.2} :=
    isClosed_eq ((continuous_along p).comp continuous_fst) ((continuous_along p).comp continuous_snd)
  have he : IsClosedEmbedding (fun x : Point X => (x,x)) := by
    rw [← funext (diag_apply p)]
    exact ((h.isClosedEmbedding_subtypeVal.comp (pullHomeo p p).isClosedEmbedding).comp
      (closed_embedding (diag p)))
  apply t2_iff_isClosed_diagonal.mpr
  rw [show Set.diagonal (Point X) = range (fun x : Point X => (x,x)) from Set.ext fun ⟨a,b⟩ =>
    ⟨fun e => ⟨a,Prod.ext rfl e⟩,fun ⟨z,hz⟩ => (congrArg Prod.fst hz).symm.trans (congrArg Prod.snd hz)⟩]
  exact he.isClosed_range

theorem affine_t2 (R : Type) [CommRing R] [Algebra ℂ R] : T2Space (Point (affine R)) := by
  have hh : IsEmbedding (fun z : Character R => (z : R → ℂ)) := ⟨⟨rfl⟩,fun _ _ he => DFunLike.ext' he⟩
  exact (hh.comp (affineHomeo R).symm.isEmbedding).t2Space

end SharpPeriods.RelativeBetti.BaseChange
