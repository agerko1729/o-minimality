module

public import PeriodMixedComparison.Strict

@[expose] public section

/-!
# Filtered comparison of regular realizations of the same relative system
-/

namespace SharpPeriods.MixedComparison

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods GeometricComparison HodgeBundles HodgeComparison

set_option autoImplicit false

noncomputable section

open scoped Classical Topology AlgebraicGeometry Schemes
variable {S : Schemes.Space} {M N L : S.left.Modules} {U : S.left.Opens}
variable [Smooth S.hom] {P : Pair S} {D E : Image P} {A : D.M ≅ E.M}
variable {l : ℕ} {depth : Fin l → ℕ}
variable (D E : Image P) (B : Bifiltered D.F depth) (t : Hodge.Decomposition.Graded D.identify B)

def Transfers (A : D.M ≅ E.M) : Prop :=
  IsComparison E D A ∧
  (∀ x, (Map.fiber A.hom x) ⁻¹' integral E x = integral D x ∧
    (Map.fiber A.hom x) ⁻¹' rational E x = rational D x) ∧
  ∃ B' : Bifiltered E.F depth, B'.shift = B.shift ∧ Preserves B B' A ∧
    ∃! s : Hodge.Decomposition.Graded E.identify B', data s = data t

theorem mixed (hd : RegularSingular D.F) (he : RegularSingular E.F) :
    E.Graded ∧ ∃! A : D.M ≅ E.M, Transfers D E B t A := by
  have hg : D.Graded := ⟨l,depth,B,⟨t⟩⟩
  obtain ⟨A,hA,_⟩ := GeometricComparison.mixed D E hd hg he
  have h : IsComparison E D A.symm := ⟨⟨hA.1.2,hA.1.1⟩,hA.2.2,hA.2.1⟩
  have h' := graded h hg
  obtain ⟨_,_,hu⟩ := GeometricComparison.mixed E D he h' hd
  exact ⟨h',A.symm,⟨h,fun x => ⟨lattice h.1.1 x,fraction h.1.1 x⟩,
    transport h B,rfl,strict h B,unique_polarization t (flags_eq h B).symm⟩,
    fun B hB => (hu B hB.1).trans (hu _ h).symm⟩

theorem equivalence (hd : RegularSingular D.F) (he : RegularSingular E.F) : D.Graded ↔ E.Graded := by
  constructor
  · rintro ⟨_,_,B,⟨t⟩⟩; exact (mixed D E B t hd he).1
  rintro ⟨_,_,B,⟨t⟩⟩; exact (mixed E D B t he hd).1

theorem specified (hd : RegularSingular D.F) (he : RegularSingular E.F)
    (B' : Bifiltered E.F depth) (e : flags B = flags B') :
    (∃! A : D.M ≅ E.M, IsComparison E D A ∧ Preserves B B' A) ∧
    (∃! s : Hodge.Decomposition.Graded E.identify B', data s = data t) := by
  have h' := (mixed D E B t hd he).1
  obtain ⟨A,hA,hu⟩ := GeometricComparison.mixed E D he h' hd
  exact ⟨⟨A,⟨hA,(strict_iff hA B B').mpr e⟩,fun _ h => hu _ h.1⟩,unique_polarization t e⟩

structure Claims : Prop where
  transport : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D E : Image P) {l : ℕ} {d : Fin l → ℕ}
    (B : Bifiltered D.F d) (t : Hodge.Decomposition.Graded D.identify B),
    RegularSingular D.F → RegularSingular E.F → E.Graded ∧ ∃! A : D.M ≅ E.M, Transfers D E B t A
  prescribed : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D E : Image P) {l : ℕ} {d : Fin l → ℕ}
    (B : Bifiltered D.F d) (t : Hodge.Decomposition.Graded D.identify B),
    RegularSingular D.F → RegularSingular E.F → ∀ (T : Bifiltered E.F d), flags B = flags T →
    (∃! A : D.M ≅ E.M, IsComparison E D A ∧ Preserves B T A) ∧
    (∃! s : Hodge.Decomposition.Graded E.identify T, data s = data t)
  bundle : ∀ {S : Schemes.Space} {M N : S.left.Modules} (A : M ≅ N) (X : Part M) (Y : Part N),
    Strict A X Y → ∃! b : X.N ≅ Y.N, b.hom ≫ Y.i = X.i ≫ A.hom

theorem verified : Claims := ⟨fun D E => mixed D E,fun D E => specified D E,unique_iso⟩

end
end SharpPeriods.MixedComparison
