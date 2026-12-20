module

public import PeriodRelativeBettiPerverse.Structure
public import PeriodRelativeBettiPerverse.Flat
public import PeriodRelativeBettiDegrees.Image

@[expose] public section

/-!
# Cohomological bounds for the rational and complex Betti complexes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Perverse

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated AlgebraicGeometry
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {K : Type} [Field K] {T : TopCat.{0}} (Z : D K T) (n : ℕ)

def Range := Z.IsGE 0 ∧ Z.IsLE ((n : ℤ)-1) ∧ smooth K T Z

theorem range_of_nat (hz : Z.IsGE 0) (vanish : ∀ k : ℕ, n ≤ k → IsZero ((H _ k).obj Z))
    (good : ∀ k : ℕ, system K T ((H _ k).obj Z)) : Range Z n := by
  refine ⟨hz,(DerivedCategory.isLE_iff _ _).mpr fun i hi => ?_,fun i => ?_⟩
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
    exact vanish k (by omega)
  rcases i with k | k
  · exact good k
  exact zero_system _ ((DerivedCategory.isGE_iff _ _).mp hz _ (by omega))

variable {Z n}

theorem Range.inside (h : Range Z n) (d : ℤ) : constructible K T d Z :=
  (mem_iff K T d Z).mpr ⟨h.2.2,⟨_,h.1⟩,⟨_,h.2.1⟩⟩

theorem positive {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] (X : DerivedCategory.Plus A)
    (L : CochainComplex A ℕ) (e : X ≅ DerivedCategory.Plus.Q.obj (Rational.positive L)) :
    X.obj.IsGE 0 :=
  ⟨⟨(Rational.positive L).obj,DerivedCategory.Plus.ι.mapIso e ≪≫
    (DerivedCategory.Plus.QCompιIso A).app (Rational.positive L),
    inferInstanceAs (CochainComplex.IsStrictlyGE (L.extend ComplexShape.embeddingUpNat) 0)⟩⟩

variable {S X Y : Schemes.Space} (p : X ⟶ S) (i : Y ⟶ X)
abbrev imageQ := (Rational.image p i).obj
abbrev imageC := (Image.image p i).obj

variable [LocallyOfFiniteType S.hom] [LocallyOfFiniteType X.hom]
    [CompactSpace X.left] [IsClosedImmersion i.left] (h : Local.Stable (family p i))

include h in
theorem zeroQ (k : ℕ) (hk : ∀ x, Subsingleton (Schemes.betti p i x k)) :
    IsZero (Rational.higher p i k) := by
  let F := family p i
  have hV (s : Schemes.Point S) : Subsingleton (F.V k s) := by
    let _ : Subsingleton (RelativeBetti.H (F.pair s) k) := hk s
    exact inferInstanceAs (Subsingleton (Module.Dual ℂ (RelativeBetti.H (F.pair s) k)))
  apply IsZero.of_iso _ (LocalSystem.rational p i k h)
  rw [IsZero.iff_id_eq_zero]
  refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)))
  apply Subtype.ext
  apply Subtype.ext
  exact funext fun s => @Subsingleton.elim _ (hV s) _ _

def BoundedBy (m : ℕ) := ∀ s k, m ≤ k → Subsingleton (Schemes.betti p i s k)

variable {m : ℕ} (hm : BoundedBy p i m)

include h hm

theorem rangeQ : Range (imageQ p i) m :=
  range_of_nat _ _ (positive (Rational.image p i) _ (Rational.scheme p i))
    (fun k hk => zeroQ p i h k (fun s => hm s k hk)) (fun k =>
      (system ℚ (Image.space S)).prop_of_iso (LocalSystem.rational p i k h).symm
        (rational_system _ k h (contracts_scheme S) (finite_fibers p i k)))

theorem rangeC : Range (imageC p i) m :=
  range_of_nat _ _ (positive (Image.image p i) _ (Image.scheme p i))
    (fun k hk => Degrees.sheaf p i h k (fun s => hm s k hk)) (fun k =>
      (system ℂ (Image.space S)).prop_of_iso (Local.localSystem p i k h).symm
        (complex_system _ k h (contracts_scheme S) (finite_fibers p i k)))

end SharpPeriods.RelativeBetti.Perverse
