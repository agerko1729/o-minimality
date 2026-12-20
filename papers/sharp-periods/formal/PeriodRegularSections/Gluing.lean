module

public import PeriodRegularSections.Local

@[expose] public section

/-!
# Recovering global algebraic sections from Betti values on charts
-/

noncomputable section

namespace SharpPeriods.RegularSections

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (C : Chart D.M)


open MixedFlags (read)
variable (v : Sect P) {U : S.left.Opens}
def Represents (s : Γ(D.M,U)) : Prop := ∀ x (hx : Schemes.origin x∈U),read D x hx s=v x

theorem separates (s t : Γ(D.M,U)) (h : ∀ x (hx : Schemes.origin x∈U),read D x hx s=read D x hx t) :
    s=t := by
  apply RationalMorphism.separates
  intro x hx w
  have k := h x hx
  rw [MixedFlags.value,MixedFlags.value] at k
  exact DFunLike.congr_fun ((D.identify.toDR x).symm.injective k) w

theorem unique {s t : Γ(D.M,U)} (h : Represents D v s) (q : Represents D v t) : s=t :=
  separates D s t (fun x hx => (h x hx).trans (q x hx).symm)

theorem of_chart (h : ∀ i,regular D C (row D C v i)) : ∃ s : C.sections,Represents D v s := by
  choose a ha _ using h
  let b := C.frame.equivFun.symm a
  have e (q : RationalEtale.Pt C.ring) : read D (Op.point C.U q) (Op.mem _ _) b=v (Op.point C.U q) := by
    apply (BoundaryMixed.read D C q).injective
    rw [BoundaryMixed.evaluated,C.frame.equivFun.apply_symm_apply]
    exact funext (fun i => (ha i q).symm)
  refine ⟨b,fun x hx => ?_⟩
  obtain ⟨q,rfl⟩ : ∃ q,Op.point C.U q=x := ⟨Op.char C.U hx,Op.point_char C.U hx⟩
  exact e q

def Algebraic := ∀ U : S.left.Opens,∃! s : Γ(D.M,U),Represents D v s

theorem glue (h : ∀ C : Chart D.M,∀ i,regular D C (row D C v i)) : Algebraic D v := by
  intro U
  choose T ht i using fun x : U => shrink D.M U x.val x.prop
  let A := fun x => (T x).U.val
  choose w hw using fun x => of_chart D (T x) v (h (T x))
  have he : D.M.presheaf.IsCompatible A w := by
    intro b c
    change Stalk.cut D.M (show A b ⊓ A c ≤ A b from inf_le_left) (w b)=
      Stalk.cut D.M (show A b ⊓ A c ≤ A c from inf_le_right) (w c)
    refine separates D _ _ (fun x hx => ?_)
    rw [MixedFlags.cut,MixedFlags.cut,hw b,hw c]
  obtain ⟨y,hy,_⟩ := (RationalMorphism.sheaf D.M).existsUnique_gluing' A U (fun x => homOfLE (i x))
    (RationalMorphism.covers A ht) w he
  have hr : Represents D v y := by
    intro p hp
    let x : U := ⟨Schemes.origin p,hp⟩
    have e : Stalk.cut D.M (i x) y=w x := hy x
    rw [← MixedFlags.cut D (i x) (ht x),e,hw x]
  exact ⟨y,hr,fun _ hs => unique D v hs hr⟩


end SharpPeriods.RegularSections
