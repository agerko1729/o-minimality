module

public import PeriodAlgebraicBundleAction.Generation

@[expose] public section

/-! # The universal property for vector fields and scalar multiplications -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAction

open AlgebraicBundle.Operators
variable {K : Type} [CommRing K] [Algebra ℂ K]

variable {L : Type} [Ring L]

namespace Algebraic
variable (T : Algebraic K L)
def pair : Algebraic K (ring K × L) where
  p := (standard K).p.prod T.p
  z := (standard K).z.prod T.z
  scale a d := Prod.ext ((standard K).scale a d) (T.scale a d)
  leibniz d a := Prod.ext ((standard K).leibniz d a) (T.leibniz d a)
  flat d e := Prod.ext ((standard K).flat d e) (T.flat d e)
def project : Projects T.pair where
  f := (ring K).subtype.comp (RingHom.fst _ _)
  left _ := rfl
  field _ := rfl
def Extends (g : ring K →+* L) := (∀a,g (mult a) = T.p a) ∧ (∀d,g (field d) = T.z d)
variable [Algebra.Smooth ℂ K]
def lift : ring K →+* L := (RingHom.snd _ _).comp (T.pair.words.subtype.comp
    (T.project.equivalence (Classical.choice (Frame.smooth K))).symm.toRingHom)
theorem mult_eq (a) : T.lift (mult a) = T.p a :=
  congrArg (fun w : T.pair.words => w.val.2) (T.project.lift_scalar _ _)
theorem field_eq (d) : T.lift (field d) = T.z d :=
  congrArg (fun w : T.pair.words => w.val.2) (T.project.lift_field _ _)
theorem universal : ∃! g,T.Extends g :=
  ⟨T.lift,⟨T.mult_eq,T.field_eq⟩,fun g h => hom_ext g T.lift
    (fun a => (h.1 a).trans (T.mult_eq a).symm) (fun d => (h.2 d).trans (T.field_eq d).symm)⟩
end Algebraic

namespace Affine
variable {Y : Type} [AddCommGroup Y] [Module K Y] (F : FormalConnection.Flat K Y)
def system : Algebraic K (AddMonoid.End Y) where
  p := Module.toAddMonoidEnd _ _
  z := F.apply.toAddMonoidHom
  scale a d := map_smul F.apply a d
  leibniz d a := AddMonoidHom.ext fun x => sub_eq_iff_eq_add.mpr (F.leibniz d a x)
  flat d e := AddMonoidHom.ext fun x => (F.bracket d e (Variation.Coordinates.commutator d e) (fun _ => rfl) x).symm

theorem flat_ext {F H : FormalConnection.Flat K Y} (h : ∀d x,F.apply d x=H.apply d x) : F=H := by
  have e : F.apply=H.apply := LinearMap.ext fun d => AddMonoidHom.ext (h d)
  cases F;cases H;cases e;rfl
theorem left_ext {A B : Left K Y} (h : A.act=B.act) : A=B := by
  cases A;cases B;cases h;rfl

variable [Algebra.Smooth ℂ K]
def lift : Left K Y where
  act := (system F).lift
  scalar a x := DFunLike.congr_fun ((system F).mult_eq a) x
theorem field_eq (u) (x) : (lift F).act (field u) x = F.apply u x :=
  DFunLike.congr_fun ((system F).field_eq u) x
theorem underlying : flat (lift F) = F := flat_ext (field_eq F)
theorem unique {A B : Left K Y} (h : flat A = flat B) : A = B :=
  left_ext (hom_ext _ _ (fun a => AddMonoidHom.ext fun x => (A.scalar a x).trans (B.scalar a x).symm)
    (fun u => congrArg (fun F : FormalConnection.Flat K Y => F.apply u) h))
def equivalence : Left K Y ≃ FormalConnection.Flat K Y where
  toFun := flat
  invFun F := lift F
  left_inv _ := unique (underlying _)
  right_inv F := underlying F
end Affine

end SharpPeriods.AlgebraicBundleAction
