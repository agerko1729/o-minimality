module

public import PeriodAlgebraicBundleFaithful.Support

@[expose] public section

/-! # The comparison has trivial kernel if compatible models exist in the lower degrees -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleFaithful
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleOrigin
open AlgebraicBundleBase AlgebraicBundleApproach
open AlgebraicGeometry CategoryTheory
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {k r : ℕ}
open AlgebraicBundle

open AlgebraicBundleCoherent AlgebraicBundleCut
open Schemes (Away localize)
open AlgebraicBundleRealization.Coordinates (old)
attribute [local instance] smooth_away AlgebraicBundleBase.smooth
variable [Algebra.Smooth ℂ K] [∀i,Algebra.Smooth K (S.R i)]
  {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n)) (V : Model S k)
def Models (k : ℕ) := ∀j,j<k → Nonempty (Model S j)
variable (L : Type) [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
omit [Algebra.Smooth ℂ K] [∀i,Algebra.Smooth K (S.R i)] in
theorem pull_models (h : Models S k) : Models (tensor L S) k :=
  fun j hj => (h j hj).map fun W => W.tensor L
omit [Algebra.Smooth ℂ K] [∀i,Algebra.Smooth K (S.R i)] in
theorem earlier {j} (h : Models S k) (hj : j≤k) : Models S j :=
  fun i hi => h i (hi.trans_le hj)
include D in
theorem coho_onto (a : K) [Algebra.Smooth ℂ (cut a)] {m : ℕ}
    (B : Coframe.Coordinates ℂ (cut a) (Fin m)) (h : Injective ((V.tensor (cut a)).map B)) :
    Surjective ((slice S a).coho k) := by
  intro x
  choose w hw using fun i => SpecializationEtale.project_surjective (k := ℂ) a ((V.tensor (cut a)).map B x i)
  obtain ⟨u,hu⟩ := V.surjective D w
  refine ⟨u,h ?_⟩
  change (V.tensor (cut a)).map B ((incl (cut a) S).coho k u)=_
  rw [V.change D,hu]
  exact funext hw
def Valid (k : ℕ) :=
  ∀(K : Type) [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K]
    (G : Diagram.Shape) (S : Rings K G) [∀i,Algebra.Smooth K (S.R i)]
    (n : ℕ) (D : Coframe.Coordinates ℂ K (Fin n)) (V : Model S k),
    Models S k → Injective (V.map D)
theorem unit (h : Models S k) (ih : ∀j,j<k → Valid j) (g : K) (i : Fin n)
    (hi : IsUnit (D.component i g)) (w : S.H k) (hw : restricted S k g w=0) : w=0 := by
  obtain ⟨hg,hc,⟨B⟩⟩ := Face.good D i g hi
  have := hc
  apply no_torsion S hg _ hw
  intro j hj
  have e : j < k := by omega
  obtain ⟨W⟩ := h j e
  exact coho_onto S D W g B (ih j e _ _ _ _ B _ (pull_models S _ (earlier S h e.le)))
theorem step (h : Models S k) (ih : ∀j,j<k → Valid j) : Injective (V.map D) := by
  apply faithful
  intro w _ g hg i
  let a := D.component i g
  let T := tensor (Away a) S
  let f := incl (Away a) S
  have u : IsUnit ((old D a).component i (localize a g)) := by
    rw [related D a i]
    exact IsLocalization.Away.algebraMap_isUnit a
  have hz : restricted T k (localize a g) (f.coho k w) = 0 :=
    ((f.graded k g w).symm.trans (congrArg _ hg)).trans (map_zero _)
  exact (Open.degree (Away a) S a k).kill w (unit T (old D a) (pull_models S _ h) ih _ _ u _ hz)
theorem valid (k : ℕ) : Valid k := by
  induction k using Nat.strongRecOn with
  | ind k ih => exact fun _ _ _ _ _ S _ _ D V h => step S D V h ih
theorem bijective (h : Models S k) : Bijective (V.map D) :=
  ⟨valid k _ _ S n D V h,V.surjective D⟩
end SharpPeriods.AlgebraicBundleFaithful


end

/-! ## The algebraic comparison on a whole affine chart -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleFaithful
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleOrigin
open AlgebraicBundleBase AlgebraicBundleApproach
open AlgebraicGeometry CategoryTheory
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {k r : ℕ}
open AlgebraicBundle

open AlgebraicBundleCoherent AlgebraicBundleCut
open Schemes (Away localize)
open AlgebraicBundleRealization.Coordinates (old)
attribute [local instance] smooth_away AlgebraicBundleBase.smooth
variable [Algebra.Smooth ℂ K] [∀i,Algebra.Smooth K (S.R i)]
  {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n)) (V : Model S k)
def LocalModels (k : ℕ) : Prop :=
  ∀I:Ideal K,I.IsMaximal → ∃a : K,a∉I ∧ Models (tensor (Away a) S) k
omit [∀i,Algebra.Smooth K (S.R i)] in
theorem local_of_global (h : Models S k) : LocalModels S k := by
  intro I hI
  exact ⟨1,fun he => hI.ne_top ((Ideal.eq_top_iff_one _).mpr he),pull_models S _ h⟩
theorem comparison (h : LocalModels S k) : Bijective (V.map D) := by
  refine ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun w hw => ?_),V.surjective D⟩
  by_contra hn
  have hi : ann S w ≠ ⊤ := fun e => hn (ann_one S w ((Ideal.eq_top_iff_one _).mp e))
  obtain ⟨I,hI,he⟩ := (ann S w).exists_le_maximal hi
  obtain ⟨a,ha,hv⟩ := h I hI
  have hf := (bijective _ (old D a) (V.tensor (Away a)) hv).1
  obtain ⟨d,hd⟩ := (Open.degree (Away a) S a k).kill w
    (hf ((vanishes S D V w hw a).trans (map_zero _).symm))
  exact ha (hI.isPrime.mem_of_pow_mem d (he hd))
attribute [local instance] AlgebraicBundleBase.baseModule
def iso (h : LocalModels S k) : S.H k ≃ₗ[K] (Fin V.size → K) :=
  LinearEquiv.ofBijective
    { toFun := V.map D
      map_add' := (V.map D).map_add
      map_smul' := V.scale_apply D }
    (comparison S D V h)
def Claims : Prop :=
  ∀(K : Type) [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K]
    (G : Diagram.Shape) (S : Rings K G) [∀i,Algebra.Smooth K (S.R i)]
    (n k : ℕ) (D : Coframe.Coordinates ℂ K (Fin n)) (V : Model S k),
    LocalModels S k → ∃! f : S.H k ≃ₗ[K] (Fin V.size → K),
      (∀w, Represents S V.E V.H.row w (f w)) ∧
      ∀ i w,V.flat.apply (D.component i) (f w)=f (rate S D k i w)
theorem verified : Claims := by
  intro K _ _ _ G S _ n k D V h
  refine ⟨iso S D V h,⟨V.represents D,V.derivative D⟩,fun f hf => ?_⟩
  apply LinearEquiv.ext
  intro w
  funext i
  apply RationalSections.coordinate_ext (AffineArithmetic.coordinates D)
  intro x
  exact ((criterion S V.E V.H.row w _).mp (hf.1 w) x i).symm.trans (V.coord D w x i).symm
end SharpPeriods.AlgebraicBundleFaithful
