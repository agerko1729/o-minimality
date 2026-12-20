module

public import PeriodSpecializationComparison.Comparison

@[expose] public section

/-!
# Mixed comparison and every rational graph specialization
-/

namespace SharpPeriods.SpecializationComparison

open Set Function SpecializationRelative SpecializationPiece CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles

set_option autoImplicit false

noncomputable section

/-!
## Compatibility of every rational filtration with the given sheaf comparison
-/

section omfull

open scoped AlgebraicGeometry
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {D E : Image P}
  {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth) (T : Bifiltered E.F depth)
  (e : D.M ≅ E.M) (U : Op S)

def Compared : Prop :=
  MixedComparison.Preserves B T e ∧
  ∀ (U : Op S) (g : Op.ring U) (A : KM (D.F.affine U) g) (C : KM (E.F.affine U) g),
    Graph B T e A C ∧ ∀ a, Grade B T e A C a ∧
      SpecializationMonodromy.Laws B A a ∧ SpecializationMonodromy.Laws T C a

theorem compared (h : GeometricComparison.IsComparison E D e) (t : Hodge.Decomposition.Graded D.identify B) :
    Compared B T e ↔ MixedComparison.flags B = MixedComparison.flags T := by
  constructor
  · exact fun ht => (MixedComparison.strict_iff h B T).mp ht.1
  intro ht
  have hp := (MixedComparison.strict_iff h B T).mpr ht
  obtain ⟨s,_,_⟩ := MixedComparison.unique_polarization t ht
  refine ⟨hp,fun U g A C => ?_⟩
  have hh := matched B T e A C h hp
  exact ⟨hh,fun a => ⟨grade B T e A C a hh,SpecializationMonodromy.laws B t A a,
    SpecializationMonodromy.laws T s C a⟩⟩

theorem explicit (h : Compared B T e) (g : Op.ring U) :
    let A := SpecializationSheaf.canonical D.F U g
    let C := SpecializationSheaf.canonical E.F U g
    Graph B T e A C ∧ ∀ a, Grade B T e A C a ∧
      SpecializationMonodromy.Laws B A a ∧ SpecializationMonodromy.Laws T C a :=
  h.2 _ _ _ _

end omfull

/-!
## Specialization of the canonical realization of the same stable relative system
-/

section omglobal

open scoped AlgebraicGeometry
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (d : ℤ)
  {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth) (t : Hodge.Decomposition.Graded D.identify B)

def Carries (e : D.M ≅ (GeometricGlobal.image P d).M) :=
  let E := GeometricGlobal.image P d
  MixedGlobal.Carries D d B t e ∧
  (∃ T : Bifiltered E.F depth,T.shift = B.shift ∧ Compared B T e ∧
    ∃! s : Hodge.Decomposition.Graded E.identify T,MixedComparison.data s = MixedComparison.data t) ∧
  ∀ T : Bifiltered E.F depth, Compared B T e ↔ MixedComparison.flags B = MixedComparison.flags T

theorem extends_mixed {e : D.M ≅ (GeometricGlobal.image P d).M} (he : MixedGlobal.Carries D d B t e) :
    Carries D d B t e := by
  have hc := he.2.1.1
  obtain ⟨T,hT,hp,ht⟩ := he.2.1.2.2
  exact ⟨he,⟨T,hT,(compared B T e hc t).mpr ((MixedComparison.strict_iff hc _ _).mp hp),ht⟩,
    fun Y => compared B Y e hc t⟩

theorem canonical (h : RegularSingular D.F) :
    (GeometricGlobal.image P d).Graded ∧ ∃! e, Carries D d B t e := by
  obtain ⟨hg,e,he,hu⟩ := MixedGlobal.canonical D d B t h
  exact ⟨hg,e,extends_mixed D d B t he,fun z hz => hu _ hz.1⟩

end omglobal

/-!
## The filtered left action on the same underlying algebraic comparison
-/

section omleft

open scoped AlgebraicGeometry
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (d : ℤ)
  (L : DModule D.M) (h : L.connection = D.F) {l : ℕ} {depth : Fin l → ℕ}
  (B : FilteredLeft L depth) (t : Hodge.Decomposition.Graded D.identify (FilteredAction.underlying L h B))

def CarriesLeft (e : D.M ≅ (GeometricGlobal.image P d).M) :=
  FilteredAction.Carries D d L h B t e ∧ Carries D d (FilteredAction.underlying L h B) t e

def ComparedLeft :=
  ∀ (l : ℕ) (depth : Fin l → ℕ) (B : FilteredLeft L depth)
    (t : Hodge.Decomposition.Graded D.identify (FilteredAction.underlying L h B)),
    (GeometricGlobal.image P d).Graded ∧ ∃! e,CarriesLeft D d L h B t e

theorem left (r : RegularSingular D.F) : ComparedLeft D d L h := by
  intro l depth B t
  obtain ⟨hg,e,he,hu⟩ := FilteredAction.canonical D d L h B t r
  exact ⟨hg,e,⟨he,extends_mixed D d _ t he.2.1⟩,fun z hz => hu _ hz.1⟩

theorem supported {C : SpecializationCategory.Family} (H : SpecializationCategory.Operations C)
    (e : SpecializationCategory.Supported C L.connection) : ComparedLeft D d L h :=
  left D d L h (GeometricComparison.singular D (h ▸ e.rational H))

end omleft

/-!
## Mixed comparison and every rational graph specialization
-/

section omClaims

open scoped AlgebraicGeometry
structure Claims : Prop where
  mixed : FilteredAction.Claims
  specialization : SpecializationMonodromy.Claims
  canonical : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (d : ℤ)
    {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth) (t : Hodge.Decomposition.Graded D.identify B),
    RegularSingular D.F → (GeometricGlobal.image P d).Graded ∧ ∃! e, Carries D d B t e
  left : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (d : ℤ)
    (L : DModule D.M) (h : L.connection = D.F),RegularSingular D.F → ComparedLeft D d L h
  category : ∀ {C : SpecializationCategory.Family}, SpecializationCategory.Operations C →
    ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (d : ℤ)
      (L : DModule D.M) (h : L.connection = D.F), SpecializationCategory.Supported C L.connection → ComparedLeft D d L h

theorem verified : Claims where
  mixed := FilteredAction.verified
  specialization := SpecializationMonodromy.verified
  canonical D d := canonical D d
  left D d := left D d
  category H _ _ _ D d L h := supported D d L h H

end omClaims

end
end SharpPeriods.SpecializationComparison
