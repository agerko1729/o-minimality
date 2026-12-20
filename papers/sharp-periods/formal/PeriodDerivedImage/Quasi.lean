module

public import PeriodDerivedImage.Acyclic
public import PeriodDerivedImage.Cone

@[expose] public section

/-!
# Quasi-isomorphisms of flasque resolutions
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.DerivedImage

variable {X Y : TopCat.{0}}

open TopCat.Sheaf (IsFlasque)
variable {K L : CochainComplex (Sh X) ℤ}

open CochainComplex

theorem cone_flasque (φ : K ⟶ L) (u : Flasque K) (v : Flasque L) : Flasque (mappingCone φ) := by
  intro p
  have := u (p+1)
  have := v p
  exact of_total _ _ _ _ (mappingCone.id_X φ p (p+1) rfl)

/-- Termwise pushforward respects quasi-isomorphisms between
bounded below flasque complexes. -/
theorem push_quasi (f : X ⟶ Y) (φ : K ⟶ L) (n m : ℤ) [K.IsStrictlyGE n] [L.IsStrictlyGE m]
    (u : Flasque K) (v : Flasque L) (h : QuasiIso φ) :
    QuasiIso ((onComplex (push f)).map φ) := by
  have := isStrictlyGE_mappingCone φ n m (min (n-1) m) (by omega) (min_le_right _ _)
  have t := push_acyclic (min (n-1) m) (cone_flasque φ u v) ((cone_iff φ).mpr h) f
  apply (cone_iff _).mp
  exact fun i => (t i).of_iso (mappingCone.mapHomologicalComplexIso φ (push f))

variable {P R : CochainComplex.Plus (Sh X)}

theorem push_plus (f : X ⟶ Y) (φ : P ⟶ R) (u : Flasque P.obj) (v : Flasque R.obj)
    (h : CochainComplex.Plus.quasiIso (Sh X) φ) :
    CochainComplex.Plus.quasiIso (Sh Y) ((push f).mapCochainComplexPlus.map φ) := by
  obtain ⟨n, hn⟩ := P.property
  obtain ⟨m, hm⟩ := R.property
  have := hn
  have := hm
  apply (CochainComplex.Plus.quasiIso_iff _ _).mpr
  exact push_quasi f φ.hom n m u v ((CochainComplex.Plus.quasiIso_iff _ _).mp h)

end SharpPeriods.DerivedImage
