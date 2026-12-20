module

public import PeriodRelativeBettiLocal

@[expose] public section

/-!
# Trivializing a whole pair over a test space and over a neighborhood
-/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.GeometricProducts

open Schemes (Point along)
open RelativeBetti.Strata (Pull)
open Cycles.Transport (Product)
variable {S X Y : Schemes.Space} (p : X ⟶ S) (i : Y ⟶ X) {B : Type} [TopologicalSpace B] (g : B → Point S)

/-- A single joint homeomorphism for the entire pair. -/
structure Trivialization where
  M : Type
  [topology : TopologicalSpace M]
  A : Set M
  map : B × M ≃ₜ Pull (along p) g
  proj : ∀ z, (map z).1.1 = z.1
  relative : ∀ z, (map z).1.2 ∈ range (along i) ↔ z.2 ∈ A

attribute [instance] Trivialization.topology

namespace Trivialization

variable {p i g} (T : Trivialization p i g)

theorem inverse (z : Pull (along p) g) : (T.map.symm z).1 = z.1.1 := by
  rw [← T.proj,Homeomorph.apply_symm_apply]

def fiber (b : B) : T.M ≃ₜ (Schemes.points p i).space (g b) where
  toFun x := ⟨(T.map (b,x)).1.2, (T.map (b,x)).2.trans (congrArg g (T.proj _))⟩
  invFun x := (T.map.symm ⟨(b,x.1),x.2⟩).2
  left_inv x := by
    have e : (⟨(b,(T.map (b,x)).1.2),(T.map (b,x)).2.trans (congrArg g (T.proj (b,x)))⟩ : Pull (along p) g) = T.map (b,x) :=
      Subtype.ext (Prod.ext (T.proj (b,x)).symm rfl)
    change (T.map.symm _).2 = _
    rw [e,Homeomorph.symm_apply_apply]
  right_inv x := by
    let z : Pull (along p) g := ⟨(b,x.1),x.2⟩
    have h : (b,(T.map.symm z).2) = T.map.symm z := Prod.ext (T.inverse z).symm rfl
    apply Subtype.ext
    change (T.map (b,(T.map.symm z).2)).1.2 = _
    rw [h,Homeomorph.apply_symm_apply]
  continuous_toFun :=
    (continuous_subtype_val.snd.comp (T.map.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _
  continuous_invFun :=
    T.map.symm.continuous.snd.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)

variable {U : Set (Point S)} (L : Trivialization p i (Subtype.val : U → Point S))

def localProduct : Product (Schemes.points p i) U where
  Model := L.M
  relative := L.A
  iso t h := L.fiber ⟨t,h⟩
  preserves t h x := (L.relative (⟨t,h⟩,x)).symm
  projection := ⟨fun z => (L.map.symm ⟨(⟨z.1.1,z.2.1⟩,z.1.2),z.2.2⟩).2,
    L.map.symm.continuous.snd.comp
      (((continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd).subtype_mk _)⟩
  inverse _ _ _ := rfl

theorem joint : L.localProduct.Joint := continuous_subtype_val.snd.comp L.map.continuous

end Trivialization

end SharpPeriods.GeometricProducts
