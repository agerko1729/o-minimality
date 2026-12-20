module

public import PeriodGeometricIntegrals.Sections
public import PeriodGeometricDirect.Strata

@[expose] public section

/-!
# A finite algebraic partition of any finite type parameter scheme
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.GeometricIntegrals

open CategoryTheory AlgebraicGeometry GeometricPeriods GeometricStrata AlgebraicBundle
open AlgebraicBundleSheet RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry AffineRings
variable {Y X : Schemes.Space} [Smooth Y.hom] (P : Pair Y) (f : X ⟶ Y)

def Modeled (C : Piece X) : Prop :=
  ∃ (A : Site X) (hs : Smooth A.space.hom), Algebra.IsStandardSmooth ℂ A.R ∧
    @Site.piece _ A hs = C ∧ Supports P.p P.i (range (A.enter ≫ f).left) ∧
    Nonempty (GeometricDirect.Basis P.p P.i P.degree (A.enter ≫ f))

theorem generic_models : Generic (Modeled P f) (fun _ => True) := by
  apply GeometricStrata.generic
  intro A _
  let j := A.enter ≫ f
  obtain ⟨a,ha,h⟩ := GeometricDirect.chart P.p P.i P.degree j
  obtain ⟨d,hd,hh⟩ := GeometricAffine.generic P j
  let q := a*d
  have hq : q ≠ 0 := mul_ne_zero ha hd
  let B := A.shrink q hq
  obtain ⟨hs,ht⟩ := h q (dvd_mul_right a d)
  have : Algebra.IsStandardSmooth ℂ B.R := hs
  have he : Smooth B.space.hom := GeometricDirect.affine_smooth
  have eq : B.enter ≫ f = Schemes.principal q ≫ j := Category.assoc _ _ _
  refine ⟨q,hq,he,B,he,hs,rfl,?_⟩
  rw [eq]
  exact ⟨hh a,ht _ le_rfl⟩

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left]

theorem partition : ∃ D : Partition X univ, ∀ C ∈ D.pieces, Modeled P f C := by
  obtain ⟨D,hD⟩ := (generic_models P f).all (by
    intro W hW
    exact ⟨univ,isOpen_univ,by simpa using hW,fun _ _ => trivial⟩)
  exact ⟨D,fun C h => (hD C h).1⟩

end SharpPeriods.GeometricIntegrals
