module

public import PeriodRelativeBettiExact.Operations

@[expose] public section

/-!
# Exactness on the rational higher direct image sheaves over any base
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite HomologicalComplex
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {S : Schemes.Space} [LocallyOfFiniteType S.hom]

namespace Operation

variable {P Q R : Position S} (f : Operation P Q) (g : Operation Q R)
  (h : ∀ U, Function.Exact (f.map.app U) (g.map.app U))

include h in
theorem map_zero : f.map ≫ g.map = 0 := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => (h U _).mpr ⟨x,rfl⟩

include h in
theorem exact_pre : (ShortComplex.mk _ _ (f.map_zero g h)).Exact := by
  let A := ShortComplex.mk _ _ (f.map_zero g h)
  rw [ShortComplex.exact_iff_isZero_homology,Functor.isZero_iff]
  intro U
  let F := (CategoryTheory.evaluation _ Rational.ModQ).obj U
  have hx : (A.map F).Exact := ((A.map F).moduleCat_exact_iff).mpr (fun x => (h U x).mp)
  exact ((ShortComplex.exact_iff_isZero_homology _).mp hx).of_iso (A.mapHomologyIso F).symm

include h in
theorem zero : f.higher ≫ g.higher = 0 := by
  rw [← f.compose]
  unfold higher
  rw [show (f.comp g).map = 0 from f.map_zero g h,CategoryTheory.Functor.map_zero,zero_comp,comp_zero]

include h in
theorem exact_sheaf : (ShortComplex.mk _ _ (f.zero g h)).Exact := by
  let F := Rational.sheaf (Image.space S)
  let A := (ShortComplex.mk _ _ (f.map_zero g h)).map F
  let B := ShortComplex.mk _ _ (f.zero g h)
  have hf : P.model.inv ≫ f.higher = F.map f.map ≫ Q.model.inv := by rw [higher,Iso.inv_hom_id_assoc]
  have hg : Q.model.inv ≫ g.higher = F.map g.map ≫ R.model.inv := by rw [higher,Iso.inv_hom_id_assoc]
  let e : A ≅ B := ShortComplex.isoMk P.model.symm Q.model.symm R.model.symm hf hg
  exact ShortComplex.exact_of_iso e ((f.exact_pre g h).map F)

theorem mono (h : ∀ U, Function.Injective (f.map.app U)) : Mono f.higher := by
  let _ (U) : Mono (f.map.app U) := (ModuleCat.mono_iff_injective _).mpr (h U)
  let _ : Mono f.map := NatTrans.mono_of_mono_app _
  unfold higher
  infer_instance

end Operation

namespace Triple
variable (A : Triple S) (j : Degree)

abbrev arrow := (A.operation j).higher

theorem zero : A.arrow j ≫ A.arrow j.next = 0 :=
  (A.operation j).zero (A.operation j.next) (fun U => (A.tube U.unop).consecutive ℚ j)

def sequence := ShortComplex.mk _ _ (A.zero j)

theorem exact_sheaf : (A.sequence j).Exact :=
  (A.operation j).exact_sheaf (A.operation j.next) (fun U => (A.tube U.unop).consecutive ℚ j)

theorem mono : Mono (A.arrow initial) :=
  (A.operation initial).mono (fun U => (A.tube U.unop).injective ℚ)

end Triple

end SharpPeriods.RelativeBetti.LongExact
