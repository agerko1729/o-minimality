module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import PeriodTube.Neighborhood

@[expose] public section

/-!
# Homotopy equivalence on every open star-convex sector
-/

namespace SharpPeriods.Tube

open Set Function Topology Filter

set_option autoImplicit false

noncomputable section

/-!
## Projection along a star-convex disc
-/

section bContract

variable (F : Type) [TopologicalSpace F] {S : Set ℂ} (a : S) (h : StarConvex ℝ (a:ℂ) S)

/-- Straight contraction in the first coordinate, retaining the chosen center. -/
def project : ContinuousMap.HomotopyEquiv (S × F) F where
  toFun := .snd
  invFun := ⟨fun x => (a,x),continuous_const.prodMk continuous_id⟩
  left_inv := by
    let f : unitInterval × (S × F) → S × F := fun p =>
      (⟨(1-(p.1:ℝ)) • (a:ℂ) + (p.1:ℝ) • (p.2.1:ℂ),
        h p.2.1.prop (sub_nonneg.mpr p.1.prop.2) p.1.prop.1 (sub_add_cancel _ _)⟩,p.2.2)
    have hf : Continuous f := by unfold f; fun_prop
    refine ⟨⟨⟨f,hf⟩,fun x => ?_,fun x => ?_⟩⟩
    · change f (0,x) = (a,x.2)
      simp [f]
    · change f (1,x) = x
      simp [f]
  right_inv := ContinuousMap.Homotopic.refl (.id F)

namespace Chart
variable {X Y : Type} [TopologicalSpace X] {q : X → ℂ × Y} (T : Chart q)

def equivalence : ContinuousMap.HomotopyEquiv T.U (fiber q) :=
  T.parameter.toHomotopyEquiv.trans (project _ origin ((convex_ball _ _).starConvex origin.prop))

theorem maps (x : T.U) : T.equivalence.toFun x = T.retract x := rfl

theorem inverse (y : fiber q) : T.equivalence.invFun y = ⟨y,T.contains y.prop⟩ := by
  change T.parameter.symm (origin,y) = _
  rw [← T.center y,Homeomorph.symm_apply_apply]

end Chart

end bContract

/-!
## Homotopy equivalence on every open star-convex sector
-/

section bSector

/-- Invariance under multiplication by a positive real number. -/
def Ray (s : Set ℂ) := ∀ (r : ℝ), 0 < r → ∀ z : ℂ, r • z ∈ s ↔ z ∈ s

structure Sector (s : Set ℂ) where
  open' : IsOpen s
  ray : Ray s
  center : ℂ
  inside : center ∈ disc ∩ s
  star : StarConvex ℝ center s

namespace Chart
variable {X Y : Type} [TopologicalSpace X] {q : X → ℂ × Y} (T : Chart q) {s : Set ℂ}

def includeSector (x : T.sector s) : T.U := ⟨x.val,x.prop.1⟩

theorem member (h : Ray s) (x : T.U) : x.val ∈ T.sector s ↔ ((T.parameter x).1:ℂ) ∈ s := by
  change x.val ∈ T.U ∧ (q x).1 ∈ s ↔ _
  rw [T.eq x,and_iff_right x.prop]
  exact h _ (T.positive _) _

def sectorParam (h : Ray s) : T.sector s ≃ₜ ↥(disc ∩ s) × ↥(fiber q) := by
  let f (x : T.sector s) := T.parameter (T.includeSector x)
  let g (y : ↥(disc ∩ s) × ↥(fiber q)) : disc × fiber q := (⟨y.1.val,y.1.prop.1⟩,y.2)
  have hf : Continuous f := T.parameter.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hg : Continuous g := by unfold g; fun_prop
  let a (x : T.sector s) : ↥(disc ∩ s) × ↥(fiber q) :=
    (⟨(f x).1.val,(f x).1.prop,(T.member h (T.includeSector x)).mp x.prop⟩,(f x).2)
  let b (y : ↥(disc ∩ s) × ↥(fiber q)) : T.sector s :=
    ⟨(T.parameter.symm (g y)).val,(T.member h _).mpr (by rw [Homeomorph.apply_symm_apply]; exact y.1.prop.2)⟩
  have ha (x : T.sector s) : g (a x) = f x := rfl
  have hb (y : ↥(disc ∩ s) × ↥(fiber q)) : T.includeSector (b y) = T.parameter.symm (g y) := rfl
  refine {
    toFun := a, invFun := b, left_inv := ?_, right_inv := ?_,
    continuous_toFun := (hf.fst.subtype_val.subtype_mk _).prodMk hf.snd,
    continuous_invFun := (T.parameter.symm.continuous.comp hg).subtype_val.subtype_mk _ }
  · intro x
    apply Subtype.ext
    change (T.parameter.symm (g (a x))).val = x.val
    rw [ha,show f x = T.parameter (T.includeSector x) from rfl,Homeomorph.symm_apply_apply]
    rfl
  · intro y
    have he : f (b y) = g y := by
      change T.parameter (T.includeSector (b y)) = _
      rw [hb,Homeomorph.apply_symm_apply]
    have he₂ := congrArg Prod.snd he
    exact Prod.ext (Subtype.ext (congrArg (fun z : disc × fiber q => z.1.val) he)) he₂

def sectorEquiv (h : Sector s) : ContinuousMap.HomotopyEquiv (T.sector s) (fiber q) :=
  (T.sectorParam h.ray).toHomotopyEquiv.trans (project _ ⟨h.center,h.inside⟩
    (((convex_ball _ _).starConvex h.inside.1).inter h.star))

theorem sector_apply (h : Sector s) (x : T.sector s) :
    (T.sectorEquiv h).toFun x = T.retract (T.includeSector x) := rfl

end Chart

end bSector

end
end SharpPeriods.Tube
