module

public import PeriodTransverseBetti.Higher
public import PeriodTransverseBetti.Logarithm

@[expose] public section

/-!
# Every finite-rank constant coefficient system is acyclic
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Contractible neighborhoods on convex coordinate sets
-/

section n0contract

open RelativeBetti (Contraction)
open RelativeBetti.Image (Adapted Basis BasisAt Covered)
open scoped Classical Topology
variable {X : Type} [TopologicalSpace X]

theorem contract {U : Set X} [ContractibleSpace U] (x : U) : Nonempty (Adapted ∅ x.val U) := by
  obtain ⟨y,hy⟩ := id_nullhomotopic U
  have h : (ContinuousMap.const U x).Homotopic (ContinuousMap.const U y) :=
    ContinuousMap.homotopic_const_iff.mpr (PathConnectedSpace.joined x y)
  obtain ⟨k⟩ := h.trans hy.symm
  exact ⟨{ path := ⟨fun z => (k z).val,continuous_subtype_val.comp k.continuous⟩
           start := fun z => congrArg Subtype.val (k.apply_zero z)
           finish := fun z => congrArg Subtype.val (k.apply_one z)
           within := fun i z => (k (i,z)).prop
           relative := fun _ _ h => h.elim }⟩

variable {n : ℕ} (s : Set (Space n))
theorem convex_basis (h : Convex ℝ s) : Basis (∅ : Set s) := by
  intro x W hW
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hW
  let U := ball x r
  have hx : x∈U := mem_ball_self hr
  let e : U ≃ₜ ↥(s ∩ ball x.val r) :=
    { toFun y := ⟨y.val.val,y.val.prop,y.prop⟩
      invFun y := ⟨⟨y.val,y.prop.1⟩,y.prop.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let _ := (h.inter (convex_ball _ _)).contractibleSpace ⟨x.val,x.prop,mem_ball_self hr⟩
  have _ := e.contractibleSpace
  exact ⟨U,isOpen_ball,hx,hb,contract ⟨x,hx⟩⟩

def Cell (X : Type) [TopologicalSpace X] :=
  ∃ (n : ℕ) (V : Set (Space n)), Convex ℝ V ∧ V.Nonempty ∧ Nonempty (X ≃ₜ V)

theorem Cell.contractible (h : Cell X) : ContractibleSpace X := by
  obtain ⟨_,_,hv,he,⟨e⟩⟩ := h
  let _ := hv.contractibleSpace he
  exact e.contractibleSpace

theorem Cell.basis (h : Cell X) : Basis (∅ : Set X) := by
  obtain ⟨_,V,hv,_,⟨e⟩⟩ := h
  exact (convex_basis V hv).homeo e.symm fun _ => Iff.rfl

theorem Cell.covered {X : TopCat.{0}} (h : Cell X) (Z : Set X) : Covered Z := by
  obtain ⟨_,V,_,_,⟨e⟩⟩ := h
  have _ := e.isEmbedding.metrizableSpace
  let _ := TopologicalSpace.metrizableSpaceMetric X
  have _ := e.isEmbedding.isInducing.secondCountableTopology
  exact ⟨{⊤},by simp,fun _ _ U _ n => RelativeBetti.Image.regular_onto Z n U (HereditarilyLindelofSpace.isLindelof _)⟩

theorem Disc.cell {g : X → ℂ} {x : X} (D : Disc g x) : Cell D.cover :=
  ⟨_,_,D.convex,D.inhabited,⟨D.logChart⟩⟩

end n0contract

/-!
## The constant sheaf on a convex chart is acyclic
-/

section n0scalar

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Mod Psh)
open scoped Classical

open DerivedImage
attribute [local instance] HasDerivedCategory.standard
variable {X Y : TopCat.{0}}
open RelativeBetti
abbrev void (X : TopCat.{0}) : TopCat.of Empty ⟶ X := TopCat.ofHom ⟨Empty.elim,continuous_of_discreteTopology⟩

def absolute (X : TopCat.{0}) : kernel (Image.restrict (void X)) ≅ Image.constant X := by
  let i := void X
  have h (U : (Opens X)ᵒᵖ) : IsIso ((kernel.ι (Image.restriction i)).app U) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact ⟨Image.scalar_inj _ _,fun v => (Image.scalar_range _ _ _).mpr (fun y => Empty.elim y)⟩
  let _ := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (kernel.ι (Image.restriction i)) h
  exact (Image.kernelIso i).symm ≪≫ (Image.sheafify X).mapIso (asIso (kernel.ι (Image.restriction i)))

theorem positive {A B : CochainComplex Mod ℕ} (f : A ⟶ B) (h : QuasiIso f) {n : ℕ}
    (ha : IsZero (A.homology n)) : IsZero (B.homology n) := by
  let _ := h
  exact ha.of_iso (asIso (HomologicalComplex.homologyMap f n)).symm

theorem scalar (h : Cell X) (n : ℕ) (hn : n≠0) : IsZero ((H X n).obj (Image.constant X)) := by
  let i := void X
  let Z := range i
  have he : Z = ∅ := by ext x;exact ⟨fun ⟨y,_⟩ => Empty.elim y,fun h => h.elim⟩
  have _ := h.contractible
  have he' : ContractibleSpace (⊤ : Opens X) := (Homeomorph.Set.univ X).contractibleSpace
  let x : (⊤ : Opens X) := ⟨Classical.choice inferInstance,trivial⟩
  have hc : Nonempty (Image.Adapted Z x.val (⊤ : Opens X)) := by rw [he];exact contract x
  have hB : Image.Basis Z := he.symm ▸ h.basis
  let e := globalIso _ (Image.resolved Z) (Image.resolution i) (Image.resolution_quasi i hB)
    (Image.covered_flasque _ (h.covered Z)) n ≪≫ (H X n).mapIso (absolute X)
  refine IsZero.of_iso ?_ e.symm
  refine positive ((Image.on ⊤).map (Image.into (Image.pre Z))) (Image.covered_quasi Z (h.covered Z) ⊤) ?_
  refine positive ((Image.on ⊤).map (Image.start i)) (Image.point_quasi i x hc.some) ?_
  apply HomologicalComplex.ExactAt.isZero_homology
  exact ShortComplex.exact_of_isZero_X₂ _ ((Image.sections _).map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ n hn))

end n0scalar

/-!
## Every finite-rank constant coefficient system is acyclic
-/

section n0powers

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Mod Psh)
open scoped Classical

open DerivedImage
attribute [local instance] HasDerivedCategory.standard
variable {X Y : TopCat.{0}}
open RelativeBetti.Image (J)
abbrev C := ModuleCat.of ℂ ℂ
abbrev V (r : ℕ) : Mod := ModuleCat.of ℂ (Fin r → ℂ)
abbrev constant (X : TopCat.{0}) : Mod ⥤ Sh X := constantSheaf (J X) Mod
abbrev cst (X : TopCat.{0}) (r : ℕ) := (constant X).obj (V r)

theorem power (A : Mod ⥤ Mod) [A.Additive] (h : IsZero (A.obj C)) (r : ℕ) :
    IsZero (A.obj (V r)) := by
  let p (i : Fin r) : V r ⟶ C := ModuleCat.ofHom (LinearMap.proj i)
  let t (i : Fin r) : C ⟶ V r := ModuleCat.ofHom (LinearMap.single ℂ (fun _ : Fin r => ℂ) i)
  have he : 𝟙 (V r) = ∑i,p i ≫ t i := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun v => ?_
    funext j
    rw [ModuleCat.hom_sum,LinearMap.sum_apply,Finset.sum_apply]
    change v j = ∑i : Fin r,Pi.single i (v i) j
    simp [Pi.single_apply]
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [←A.map_id,he,A.map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [A.map_comp,h.eq_of_tgt (A.map _) 0,zero_comp]

theorem finite_rank (h : Cell X) (n : ℕ) (hn : n≠0) (r : ℕ) : IsZero ((H X n).obj (cst X r)) := by
  have _ : (constant X).Additive := inferInstanceAs (((Functor.const (Opens X)ᵒᵖ) ⋙ RelativeBetti.Image.sheafify X).Additive)
  have _ : (H X n).Additive := Functor.instAdditiveComp (Higher (end_ X) n) (stalk (X:=Point) ())
  exact power (constant X ⋙ H X n) (scalar h n hn) r

end n0powers

end
end SharpPeriods.TransverseBetti
