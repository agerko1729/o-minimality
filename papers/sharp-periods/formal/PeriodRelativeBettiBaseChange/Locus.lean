module

public import PeriodRelativeBettiBaseChange.Assemble
public import PeriodRelativeBettiBaseChange.Relation

@[expose] public section

/-!
# Global semialgebraic models for all Hausdorff finite-type complex schemes and algebraic images
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open SharpLN.LN Set Topology Stokes.Description Hyperdescent CategoryTheory AlgebraicGeometry
open scoped Classical Schemes Geometric
open Schemes RealCharts

namespace Padding

variable {X Y S : Space} {m : ℕ} [LocallyOfFiniteType X.hom]

theorem coherent (G : Cover X m) : (collection G).Coherent := by
  intro i j k p q hp hq
  have h := relation (G.chart i) (G.chart j) (𝟙 X) (𝟙 X) hp hq
  refine h.of_iff fun t => ?_
  simp only [Rel,overlap,along,Category.comp_id,collection]

theorem valid [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] (C : Chart X) (p : X ⟶ S) (q : Y ⟶ S) :
    (chart C).Valid (fun x => along p x ∈ range (along q)) := by
  obtain ⟨m,⟨D⟩⟩ := exists_cover Y
  let Q (i) (v) := ∃ t, Rel C (D.chart i) p q v t
  have h (i) : Described (Q i) := Described.ex fun hu ht => relation _ _ _ _ (Tuple.copy hu) ht
  refine ⟨_,Described.any h,fun x => ?_⟩
  constructor
  · rintro ⟨y,he⟩
    obtain ⟨i,t,rfl⟩ := (collection D).covers y
    exact ⟨i,t.val,x,t,rfl,rfl,he.symm⟩
  rintro ⟨i,_,z,t,he,_,hh⟩
  exact ⟨_,hh.symm.trans (congrArg (fun u => along p ((chart C).f u)) (Subtype.ext he))⟩

theorem image_valid [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] (C : Chart X) (q : Y ⟶ X) :
    (chart C).Valid (· ∈ range (along q)) := by
  simpa only [along,Category.comp_id] using valid C (𝟙 X) q

theorem fiber_valid (C : Chart X) (p : X ⟶ S) (s : Point S) :
    (chart C).Valid (fun x => along p x = s) := by
  have : LocallyOfFiniteType (affine ℂ).hom := by
    rw [show (affine ℂ).hom = 𝟙 Ground from Spec.map_id _]
    exact inferInstanceAs (LocallyOfFiniteType (𝟙 Ground))
  obtain ⟨Q,hq,he⟩ := valid C p s
  refine ⟨Q,hq,fun x => Iff.trans ?_ (he x)⟩
  constructor
  · intro h
    exact ⟨𝟙 _,(Category.id_comp _).trans h.symm⟩
  rintro ⟨v,hv⟩
  have : v = 𝟙 _ := by
    apply Over.OverMorphism.ext
    have h : (affine ℂ).hom = 𝟙 Ground := Spec.map_id _
    have e := to_base v
    rw [h] at e
    exact (Category.comp_id v.left).symm.trans e
  rw [this,along,Category.id_comp] at hv
  exact hv.symm

theorem global [CompactSpace X.left] [T2Space (Point X)] :
    ∃ (k : ℕ) (A : Set (RealSpace k)) (e : Point X ≃ₜ A), Described (· ∈ A) ∧
      ∀ P : Set (Point X), (∀ C, (chart C).Valid (· ∈ P)) → Described (· ∈ (Subtype.val ∘ e) '' P) := by
  obtain ⟨m,⟨G⟩⟩ := exists_cover X
  let H := collection G
  exact ⟨H.dim,H.ambient,H.homeo,H.model (coherent G),fun _ hp => H.tame (coherent G) (fun i => hp (G.chart i))⟩

end Padding

end SharpPeriods.RelativeBetti.BaseChange
