module

public import PeriodRelativeBettiPerverse.Local

@[expose] public section

/-!
# The middle perverse t-structure on the one-stratum constructible category
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Perverse

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
attribute [local instance] HasDerivedCategory.standard

variable (K : Type) [Field K] (T : TopCat.{0}) (d : ℤ)

/-- Bounded complexes with finite-dimensional, locally constant
cohomology. Translating the bounds leaves this property unchanged. -/
abbrev constructible := smooth K T ⊓ (uniform d (Sh K T)).bounded

theorem mem_iff (X : D K T) :
    constructible K T d X ↔ smooth K T X ∧ (standard (Sh K T)).bounded X := by
  refine and_congr_right fun _ => and_congr ?_ ?_
  · constructor
    · rintro ⟨n,hn⟩
      exact ⟨n-d,(ge_iff _ _ _ _).mp hn⟩
    · rintro ⟨n,hn⟩
      refine ⟨n+d,(ge_iff _ _ _ _).mpr ?_⟩
      rwa [add_sub_cancel_right]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n-d,(le_iff _ _ _ _).mp hn⟩
  · rintro ⟨n,hn⟩
    refine ⟨n+d,(le_iff _ _ _ _).mpr ?_⟩
    rwa [add_sub_cancel_right]

abbrev Objects := (constructible K T d).FullSubcategory
abbrev incl := (constructible K T d).ι

def t : TStructure (Objects K T d) := (constructible K T d).tStructure (uniform d (Sh K T))

theorem bounds : Bounds d (t K T d) (incl K T d) :=
  ⟨fun _ _ h => ⟨h.le⟩,fun _ _ h => ⟨h.ge⟩⟩

theorem support_iff (X : Objects K T d) (n : ℤ) :
    (t K T d).IsLE X n ↔ ∀ k > n-d, IsZero ((H _ k).obj X.obj) :=
  ((constructible K T d).tStructure_isLE_iff _ X n).trans (support _ _ X.obj n)

theorem cosupport_iff (X : Objects K T d) (n : ℤ) :
    (t K T d).IsGE X n ↔ ∀ k < n-d, IsZero ((H _ k).obj X.obj) :=
  ((constructible K T d).tStructure_isGE_iff _ X n).trans (cosupport _ _ X.obj n)

abbrev Hperv (n : ℤ) := cohom (t K T d) n
abbrev embed := (t K T d).heart.ι ⋙ incl K T d
abbrev place := single (Sh K T) 0 ⋙ shiftFunctor (D K T) d

/-- Natural comparison of perverse cohomology on a single
stratum with the ordinary cohomology sheaf shifted by its
complex dimension. -/
def localFormula (k : ℤ) :
    Hperv K T d (k+d) ⋙ embed K T d ≅ (incl K T d ⋙ H _ k) ⋙ place K T d := by
  have e := (bounds K T d).cohom (k+d)
  rw [add_sub_cancel_right] at e
  exact (Functor.associator _ _ _).symm ≪≫ e ≪≫ Functor.isoWhiskerLeft _ (shiftSingle _ d).symm

end SharpPeriods.RelativeBetti.Perverse
