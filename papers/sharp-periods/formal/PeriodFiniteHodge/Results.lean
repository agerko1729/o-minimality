module

public import PeriodFiniteHodge.Rational
public import PeriodFiniteHodge.RankOne
public import PeriodFiniteHodge.Bounds

@[expose] public section

/-!
# When a regular realization carries a rational structure of a single Hodge type
-/

noncomputable section

open Set Function Module
open scoped Classical ComplexOrder

namespace SharpPeriods.FiniteHodge

open CategoryTheory AlgebraicGeometry GeometricPeriods AlgebraicBundle HodgeBundles Hodge.Decomposition
open scoped Schemes AlgebraicGeometry
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P)

variable (P) in
theorem finite_iff : FiniteMonodromy P ↔ Nonempty (Form P) := by
  refine ⟨fun h => ⟨form P h⟩,?_⟩
  rintro ⟨f⟩ x
  refine (group_finite (f.good x)).subset ?_
  rintro _ ⟨γ,rfl⟩
  exact ⟨fun v hv => (RationalHodge.lattice P γ 1 γ.target v).mpr hv,f.flat γ⟩

variable (a : ℤ) (E : Form P)

structure Conclusion : Prop where
  pure : D.Graded
  data : RationalHodge.Conclusion (MixedComparison.data (graded D a E))
  type : ∀ x p, ((filtration D a).G p).space D.identify x = if p ≤ a then ⊤ else ⊥
  form : ∀ x i v w, ((graded D a E).H x i).B (ofGr D a x i v) (ofGr D a x i w) = E.B x v w
  integral : ∀ x, RationalHodge.Scaled (MixedComparison.data (graded D a E)) x 1
  comparison : ∀ d, RegularSingular D.F →
    ∃! A : D.M ≅ (GeometricGlobal.image P d).M,
      RationalHodge.Carries D (filtration D a) d (graded D a E) A

theorem conclusion : Conclusion D a E where
  pure := polarized D E
  data := RationalHodge.conclusion (RationalHodge.weights _) (rational D a E)
  type := hodge D a
  form x i := eval D a x i E
  integral x i v hv w hw := by
    rw [one_smul]
    exact (good D a x i E).integral _ hv _ hw
  comparison d h := (RationalHodge.comparison D _ d _ h (rational D a E)).2

theorem finite (h : FiniteMonodromy P) : ∃ E : Form P, ∀ D : Image P, ∀ a, Conclusion D a E :=
  ⟨form P h,fun D a => conclusion D a _⟩

end SharpPeriods.FiniteHodge
