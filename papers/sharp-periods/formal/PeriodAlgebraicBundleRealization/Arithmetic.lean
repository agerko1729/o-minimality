module

public import PeriodAlgebraicBundleRealization.Coordinates
public import PeriodAlgebraicBundleRealization.Transfer

@[expose] public section

/-! # Commuting scalars under a lifted coordinate -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRealization

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleSheet
namespace Generic
variable {r : ℕ} (f : K →ₐ[ℂ] L)
abbrev copy := FreeConnection.copy f (FreeConnection.standard L r)
theorem copied (x : Fin r → K) : copy f x = f ∘ x :=
  funext fun i => by simpa [FreeConnection.standard] using FreeConnection.copy_repr f (FreeConnection.standard L r) x i
theorem copies (i : Fin r) : copy f (Pi.single i 1) = Pi.single i 1 := by
  rw [copied];funext j;by_cases h:j=i <;> simp [h]
variable (L) [Algebra K L] [IsScalarTower ℂ K L]
    (a : K) [IsLocalization.Away a L] {m : ℕ} (E : Coframe.Coordinates ℂ L (Fin m))
    {S : Rings K G} [∀i,Algebra.Smooth K (S.R i)] [∀i,Algebra.Smooth L ((tensor L S).R i)]
    {k : ℕ} (A : Ready S k) (q : L →ₐ[ℂ] M) (p : K →ₐ[ℂ] M)
    (he : ∀ b,q (Open.base L b) = p b)
    (i : Fin m) (δ : Derivation ℂ M M) (hd : ∀ b,q (diff E i b)=δ (q b))
abbrev pull := FreeConnection.flat A.D (connection A) p (FreeConnection.standard M A.r)
include he hd in
theorem initial (b) :
    copy q (der (Shift L A a E) i (Open.base L ∘ b)) = (pull A p).apply δ (copy p b) := by
  rw [rate,map_sum,FreeConnection.flat_copy]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FreeConnection.copy_smul,derivative]
  have h : q (Transfer.jac (Open.base L) A.D E i j) = δ (p (A.D.x j)) := by rw [hd,he]
  rw [h]
  congr 1
  rw [copied,copied]
  exact funext fun _ => he _
include he hd in
theorem intertwines (x : Fin A.r → L) : copy q (der (Shift L A a E) i x) = (pull A p).apply δ (copy q x) := by
  let V := FreeConnection.standard L A.r
  have e (j) : copy q (der (Shift L A a E) i (V j)) = (pull A p).apply δ (copy q (V j)) := by
    have hh := initial L a E A q p he i δ hd (Pi.single j 1)
    rw [← copied,copies,copies] at hh
    rw [show V j=Pi.single j 1 from Pi.basisFun_apply _ _ _,copies];exact hh
  rw [← V.sum_repr x]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [leibniz,map_add,FreeConnection.copy_smul,FreeConnection.copy_smul,FreeConnection.copy_smul,
    FormalConnection.Flat.leibniz,e,hd]
end Generic

end SharpPeriods.AlgebraicBundleRealization


end

/-! ## Global nilpotence in every generic frame -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRealization

open AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut
open Subcover Horizontal.Principal
variable {K : Type} [CommRing K] [Algebra ℂ K] [IsDomain K] [Algebra.Smooth ℂ K]
  {G : Diagram.Shape} {S : Rings K G} [∀i,Algebra.Smooth K (S.R i)] {k : ℕ} (A : Ready S k)

set_option maxHeartbeats 1200000 in
theorem arithmetic : FreeConnection.Arithmetic A.D (connection A) := by
  intro L _ _ _ _ _ m _ _ he T hT hz hc
  let e := (Module.finBasis (FunctionField m) L).equivFun
  let E := Coframe.finite e he hT
  obtain ⟨a,ha,⟨H⟩⟩ := Coordinates.principal A.D E
  let R := Loc a
  let U := tensor R S
  have : Algebra.Etale K R := Algebra.Etale.of_isLocalizationAway a
  have : Algebra.Smooth ℂ R := Algebra.Smooth.comp ℂ K R
  have : ∀i,Algebra.Smooth R (U.R i) := smooth R S
  let A' := Shift R A a H.coordinate
  let p := Open.base (K := K) L
  let q := Coordinates.field L ha
  let P := W A'
  let B := FreeConnection.partials A.D (connection A) p T hz hc
  let g := (Generic.copy q).comp (basis A').symm.toLinearMap.toAddMonoidHom
  have gb (x) : g (basis A' x) = Generic.copy q x := by
    change Generic.copy q ((basis A').symm (basis A' x)) = _
    rw [LinearEquiv.symm_apply_apply]
  let f : WeylKatz.Map B P (WeylKatz.scalar (n := m)) WeylKatz.position := {
    hom := g
    scalar c x := by
      obtain ⟨x,rfl⟩ := (basis A').surjective x
      rw [← map_smul,gb,gb,← IsScalarTower.algebraMap_smul R,FreeConnection.copy_smul,q.commutes,he]
      rfl
    coord i x := by
      obtain ⟨x,rfl⟩ := (basis A').surjective x
      change g (restricted U k (H.x i) (basis A' x)) = _
      rw [← mult,gb,gb,FreeConnection.copy_smul,H.position];rfl
    deriv i x := by
      obtain ⟨x,rfl⟩ := (basis A').surjective x
      rw [← sends,gb,gb]
      exact Generic.intertwines R a H.coordinate A q p (Coordinates.eval L ha)
        i (AlgebraicBundle.FieldPoint.vectorField T hz i) (H.derivative i) x }
  have hf : f.Generates := by
    let v := FreeConnection.standard L A.r
    apply top_unique
    rw [← v.span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨j,rfl⟩
    refine ⟨basis A' (Pi.single j 1),?_⟩
    change g _ = _
    rw [gb,Generic.copies,show v j=Pi.single j 1 from Pi.basisFun_apply _ _ _]
  have hP := (U.respects A'.D (U.smooth A'.D)).regular k (U.regular A'.D _)
  let I := LinearEquiv.refl L (Fin A.r → L)
  exact ⟨A.r,I,f.arithmetic I e hT hP.1 WeylKatz.eval_injective hf⟩

end SharpPeriods.AlgebraicBundleRealization
