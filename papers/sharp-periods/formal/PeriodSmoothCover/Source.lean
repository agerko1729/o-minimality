module

public import PeriodSmoothCover.Sum
public import PeriodSmoothCover.Affine
public import PeriodHypercover.Lifts

@[expose] public section

/-!
# A single smooth affine source for an affine complex scheme
-/

noncomputable section

open Set Filter Function MvPolynomial
open scoped Classical Topology SharpPeriods.AffineRings

namespace SharpPeriods.SmoothCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes


structure Source (B : Schemes.Space) where
  Y : Schemes.Space
  [affine : IsAffine Y.left]
  [smooth : Smooth Y.hom]
  map : Y ⟶ B
  lifts : Hypercover.Lifts (Schemes.along map)

attribute [instance] Source.affine Source.smooth

theorem union {B : Schemes.Space} {I : Type} [Finite I] (X : I → Schemes.Space)
    [∀ i, IsAffine (X i).left] [∀ i, Smooth (X i).hom] (f : ∀ i, X i ⟶ B)
    (h : ∀ (x : ℕ → Schemes.Point B) b, Tendsto x atTop (𝓝 b) →
      ∃ (i : I) (φ : ℕ → ℕ) (y : ℕ → Schemes.Point (X i)) (a : Schemes.Point (X i)),
        StrictMono φ ∧ Tendsto y atTop (𝓝 a) ∧
        Schemes.along (f i) a = b ∧ ∀ n, Schemes.along (f i) (y n) = x (φ n)) :
    Nonempty (Source B) := by
  refine ⟨⟨disjoint X,desc X f,fun x b hx => ?_⟩⟩
  obtain ⟨i,φ,y,a,hφ,hy,hb,he⟩ := h x b hx
  have e : Schemes.along (desc X f) ∘ Schemes.along (inj X i) = Schemes.along (f i) := by
    rw [← Schemes.along_comp,inj_desc]
  exact ⟨φ,Schemes.along (inj X i) ∘ y,Schemes.along (inj X i) a,hφ,
    ((Schemes.continuous_along _).tendsto a).comp hy,
    (congrFun e a).trans hb,fun n => (congrFun e _).trans (he n)⟩

theorem spec_smooth (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A] :
    Smooth (Schemes.affine A).hom :=
  (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr inferInstance)

theorem spec (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] :
    Nonempty (Source (Schemes.affine A)) := by
  obtain ⟨T,hT⟩ := affine A
  let e := (Fintype.equivFin T).symm
  let u := fun i => (e i).val
  let Y := fun i => Schemes.affine (u i).R
  have : ∀ i, Smooth (Y i).hom := fun i => spec_smooth (u i).R
  have : ∀ i, IsAffine (Y i).left := fun i => Schemes.affine_isAffine (u i).R
  refine union Y (fun i => Schemes.specMap (u i).map) fun x b hx => ?_
  let H := Schemes.affineHomeo A
  obtain ⟨L,hL,h⟩ := hT _ _ ((H.symm.continuous.tendsto b).comp hx)
  let i := e.symm ⟨L,hL⟩
  rw [← show u i = L from congrArg Subtype.val (e.apply_symm_apply _)] at h
  obtain ⟨φ,y,a,hφ,hy,hb,he⟩ := h
  let G := Schemes.affineHomeo (u i).R
  have eq (c : Point (u i).R) : Schemes.along (Schemes.specMap (u i).map) (G c) =
      H (c.comp (u i).map) := (Schemes.spec_comp _ _).symm
  exact ⟨i,φ,G ∘ y,G a,hφ,(G.continuous.tendsto a).comp hy,
    (eq a).trans ((congrArg H hb).trans (H.apply_symm_apply _)),
    fun n => (eq _).trans ((congrArg H (he n)).trans (H.apply_symm_apply _))⟩

end SharpPeriods.SmoothCover
