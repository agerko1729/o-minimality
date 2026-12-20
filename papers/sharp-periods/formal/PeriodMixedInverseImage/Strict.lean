module

public import PeriodMixedInverseImage.Categorical
public import PeriodMixedInverseImage.Bifiltration

@[expose] public section

/-!
# Strictness for arbitrary specified flags
-/

namespace SharpPeriods.MixedInverseImage

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison

set_option autoImplicit false

noncomputable section

open scoped AlgebraicGeometry Schemes Classical
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom] {f : X ⟶ Y}
  {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f) (D : Image P) (E : Image Q)
variable {k : AlgebraicBundleInverse.Inverse f D.M ≅ E.M}
  (hk : AlgebraicBundleInverse.Agrees f C D E k) (hE : AlgebraicBundle.Rational E.F) (hD : RegularSingular D.F)
  (A : Part D.M)
variable (Z : Part E.M)
open AlgebraicBundleInverse

include hk hE hD in
theorem equal_iff : Equal C D E A Z ↔ ∀ (U : Op X) (v : Op.sections U E.M),
    v∈Z.sections U ↔ TransverseSpecialization.Tests f U C D E A v := by
  constructor
  · intro a U v
    rw [Part.sections,MixedComparison.flag_iff]
    exact forall_congr' (fun x => imp_congr_right (fun _ => by rw [a x];rfl))
  intro he x
  have h : ∀ U,Z.sections U = (part C D E hk hE hD A).sections U := by
    intro U;ext v;rw [he,belongs]
  rw [←space C D E A (cover C D E hk hE hD A)]
  exact le_antisymm (Part.le_space _ _ _ (fun U => (h U).le) x) (Part.le_space _ _ _ (fun U => (h U).ge) x)

include hk hE hD in
theorem strict_iff : Pulled D E k A Z ↔ Equal C D E A Z := by
  let T := part C D E hk hE hD A
  have he : Equal C D E A T := space C D E A (cover C D E hk hE hD A)
  obtain ⟨v,hv,_⟩ := pulled C D E hk hE hD A
  change Inverse f A.N ≅ T.N at v
  change v.hom ≫ T.i = _ at hv
  constructor
  · rintro ⟨w,hw,_⟩
    have e : v.hom ≫ T.i = w.hom ≫ Z.i := hv.trans hw.symm
    have h₁ : v.inv ≫ w.hom ≫ Z.i = T.i := by rw [←e,Iso.inv_hom_id_assoc]
    have h₂ : w.inv ≫ v.hom ≫ T.i = Z.i := by rw [e,Iso.inv_hom_id_assoc]
    have aux (L J : Part E.M) (g : L.N ⟶ J.N) (hg : g ≫ J.i = L.i) : L ≤ J := by
      rintro U _ ⟨u,rfl⟩
      exact ⟨Map.app g U.val u,congrArg (fun z => Map.app z U.val u) hg⟩
    exact fun x => (le_antisymm
      (Part.le_space _ _ _ (aux Z T (w.inv ≫ v.hom) (by rw [Category.assoc,h₂])) x)
      (Part.le_space _ _ _ (aux T Z (v.inv ≫ w.hom) (by rw [Category.assoc,h₁])) x)).trans (he x)
  intro h
  have eq : MixedComparison.Strict (Iso.refl E.M) T Z := by
    intro U
    rw [show Map.app (Iso.refl E.M).hom U = LinearMap.id from rfl,Submodule.map_id]
    ext a
    rw [MixedComparison.flag_iff E,MixedComparison.flag_iff E]
    exact forall_congr' fun x => by rw [he x,h x]
  obtain ⟨w,hw,_⟩ := MixedComparison.unique_iso _ _ _ eq
  have u : (v ≪≫ w).hom ≫ Z.i = (Scheme.Modules.pullback f.left).map A.i ≫ k.hom := by
    rw [Iso.trans_hom,Category.assoc,hw,Iso.refl_hom,Category.comp_id,hv]
  exact ⟨v ≪≫ w,u,fun _ h' => Iso.ext ((cancel_mono Z.i).mp (h'.trans u.symm))⟩

end
end SharpPeriods.MixedInverseImage
