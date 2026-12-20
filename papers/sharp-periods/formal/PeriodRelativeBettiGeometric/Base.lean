module

public import PeriodRelativeBettiGeometric.Atlas
public import PeriodSchemes.Continuous

@[expose] public section

/-!
# Base change of compatible products on complex points
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Geometric

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry
open scoped Schemes
open Schemes (Point along)
open Strata (Pull)

variable {S X Y T : Schemes.Space} (p : X ⟶ S) (f : Y ⟶ X) (u : T ⟶ S)
  {B : Type} [TopologicalSpace B] (g : C(B,Point T))

def changed : Pull (along (Schemes.pr₂ p u)) g ≃ₜ Pull (along p) (along u ∘ g) where
  toFun z := ⟨(z.1.1,along (Schemes.pr₁ p u) z.1.2),(Schemes.square_apply p u _).trans (congrArg (along u) z.2)⟩
  invFun z := ⟨(z.1.1,Schemes.join p u z.1.2 (g z.1.1) z.2),Schemes.join_snd p u z.1.2 (g z.1.1) z.2⟩
  left_inv z := by
    have h := (Schemes.square_apply p u z.1.2).trans (congrArg (along u) z.2)
    exact Subtype.ext (Prod.ext rfl (Schemes.pull_ext p u (Schemes.join_fst p u _ _ h)
      ((Schemes.join_snd p u _ _ h).trans z.2.symm)))
  right_inv z := Subtype.ext (Prod.ext rfl (Schemes.join_fst p u _ _ z.2))
  continuous_toFun := (continuous_subtype_val.fst.prodMk
    ((Schemes.continuous_along _).comp continuous_subtype_val.snd)).subtype_mk _
  continuous_invFun := by
    let h : Pull (along p) (along u ∘ g) → Schemes.matching p u :=
      fun z => ⟨(z.1.2,g z.1.1),z.2⟩
    have hh : Continuous h :=
      (continuous_subtype_val.snd.prodMk (g.continuous.comp continuous_subtype_val.fst)).subtype_mk _
    exact (continuous_subtype_val.fst.prodMk ((Schemes.pullHomeo p u).symm.continuous.comp hh)).subtype_mk _

theorem changed_locus (z : Pull (along (Schemes.pr₂ p u)) g) :
    z ∈ locus _ _ (range (along (Schemes.pullMap p u f))) ↔ changed p u g z ∈ locus _ _ (range (along f)) :=
  Schemes.pull_mem p u f z.1.2

def rebase (K : Covered (along p) (along u ∘ g) (range (along f))) :
    Covered (along (Schemes.pr₂ p u)) g (range (along (Schemes.pullMap p u f))) :=
  K.mapHomeo _ _ (changed p u g).symm (fun _ => rfl) fun z => by
    rw [changed_locus,Homeomorph.apply_symm_apply]

def Supports (W : Set S.left) := Productive (along p) (range (along f)) (Schemes.origin ⁻¹' W)

theorem Supports.pull {W : Set S.left} (h : Supports p f W) :
    Supports (Schemes.pr₂ p u) (Schemes.pullMap p u f) (u.left ⁻¹' W) := by
  intro B _ _ g hg
  obtain ⟨K⟩ := h B ⟨along u ∘ g,(Schemes.continuous_along u).comp g.continuous⟩ hg
  exact ⟨rebase p f u g K⟩

theorem Supports.restricted {W : Set S.left} (h : Supports p f W) (hu : range u.left ⊆ W) :
    Supports (Schemes.pr₂ p u) (Schemes.pullMap p u f) univ :=
  (Supports.pull p f u h).mono fun _ _ => hu ⟨_,rfl⟩

end SharpPeriods.RelativeBetti.Geometric
