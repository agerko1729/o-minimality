module

public import PeriodPureFibers.Space

@[expose] public section

/-! # The canonical form filtration on the actual relative singular cohomology of a fiber -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureFibers
open AlgebraicBundleCech PureForms PureCech Schemes CoverIndependence LocalPeriods
variable {S X Y : Space} (p : X ⟶ S) (b : Y ⟶ X) (x : Point S)

abbrev fiber : Patch S := ⟨CommRingCat.of ℂ,x⟩
abbrev scalar : (fiber x).parameter := specMap idPoint

theorem parameter : (fiber x).base (scalar x) = x := by
  change specMap (AlgHom.id ℂ ℂ) ≫ x = x
  rw [spec_id,Category.id_comp]

abbrev classes (k : ℕ) := Module.Dual ℂ (Schemes.betti p b x k)

def move {y z : Point S} (e : y = z) (k : ℕ) : classes p b y k ≃ₗ[ℂ] classes p b z k :=
  e ▸ LinearEquiv.refl ℂ (classes p b y k)

variable [LocallyOfFiniteType S.hom]
def moveFiber (k : ℕ) : PureCech.Dual (b:=pullMap p x b) (pr₂ p x) k idPoint ≃ₗ[ℂ] classes p b x k :=
  (LocalPeriods.compare p b (fiber x) (scalar x) k).symm.dualMap.trans (move p b (parameter x) k)

omit [LocallyOfFiniteType S.hom] in
theorem joint_smooth [Smooth (pr₂ (b ≫ p) x).left] :
    Smooth (pullMap p x b ≫ pr₂ p x).left := by
  rw [pullMap_snd]; infer_instance

omit [LocallyOfFiniteType S.hom] in
theorem joint_mono [IsClosedImmersion b.left] : Mono (pullMap p x b).left := by
  have h : ∀{U V : Space} (a : U ⟶ V) [IsClosedImmersion a.left], Mono a.left := fun a _ => inferInstance
  exact h (pullMap p x b)


omit [LocallyOfFiniteType S.hom] in
theorem limit_map {W Z : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
    (k : ℕ) (F : ℤ → Submodule ℂ W) (e : W ≃ₗ[ℂ] Z)
    (h : Antitone F ∧ (∀ j ≤ 0,F j = ⊤) ∧ ∀ j : ℤ,(k:ℤ)<j → F j = ⊥) :
    Antitone (fun j => (F j).map e.toLinearMap) ∧
      (∀j ≤ 0,(F j).map e.toLinearMap = ⊤) ∧ ∀ j : ℤ,(k:ℤ)<j → (F j).map e.toLinearMap = ⊥ := by
  refine ⟨fun _ _ a => Submodule.map_mono (h.1 a),fun j a => ?_,fun j a => ?_⟩
  · rw [h.2.1 j a,Submodule.map_top,LinearMap.range_eq_top.mpr e.surjective]
  rw [h.2.2 j a,Submodule.map_bot]

attribute [local instance] joint_smooth joint_mono
variable [IsClosedImmersion b.left] [Smooth (pr₂ p x).left] [Smooth (pr₂ (b ≫ p) x).left]
  [IsSeparated (pr₂ p x).left] [CompactSpace (pull p x).left]

/-- Ordinary de Rham filtration of the individual smooth fiber,
transported to the intrinsic relative singular cohomology. -/
def flag (k : ℕ) (j : ℤ) : Submodule ℂ (classes p b x k) :=
  (canonical (pr₂ p x) (pullMap p x b) k j).map (moveFiber p b x k).toLinearMap

def Strict := strict (pr₂ p x) (pullMap p x b)

theorem limits (k : ℕ) : Antitone (flag p b x k) ∧
    (∀ j ≤ 0,flag p b x k j = ⊤) ∧ ∀ j : ℤ,(k:ℤ) < j → flag p b x k j = ⊥ := by
  exact limit_map k _ (moveFiber p b x k) (bounded (pr₂ p x) (pullMap p x b) k)

variable {m} {C : Cover (pull p x) m} (T : Regions C (pullMap p x b))
  (E : AffineRings.Layout (T.covering (pr₂ p x)).cochains)

def integrate (k : ℕ) : (diagram T (pr₂ p x)).H k ≃ₗ[ℂ] classes p b x k :=
  (integration T (pr₂ p x) E k).trans (moveFiber p b x k)

theorem computed (k : ℕ) :
    flag p b x k = fun j => (F (diagram T (pr₂ p x)) k j).map (integrate p b x T E k).toLinearMap := by
  funext j
  rw [flag,computes _ _ T E,integrate,LinearEquiv.coe_trans,Submodule.map_comp]
  rfl


theorem detects (k j) (v : (diagram T (pr₂ p x)).H k) :
    integrate p b x T E k v ∈ flag p b x k j ↔ v ∈ F (diagram T (pr₂ p x)) k j := by
  rw [computed p b x T E,Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]

end SharpPeriods.PureFibers
