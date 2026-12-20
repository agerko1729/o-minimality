module

public import PeriodEtale.Unrestricted
public import PeriodRationalMorphism.Horizontal

@[expose] public section

/-!
# Pointwise frames on the faces of a semialgebraic triangulation
-/

namespace SharpPeriods.RationalMorphism

open Set Function Filter AlgebraicBundle RationalEtale RationalTransport

set_option autoImplicit false

noncomputable section

/-!
## Frames of a solution sheaf along a homotopy
-/

section mLift

open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
variable [AlgebraicGeometry.Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
variable (F : Connection M) {Z : Type} [TopologicalSpace Z]
  (x : Schemes.Point X) (p : Z → Schemes.Point X) (H : C(unitInterval × Z,Schemes.Point X))
  (h₀ : ∀ z, H (0,z) = x) (h₁ : ∀ z, H (1,z) = p z)

def route (z : Z) : Path x (p z) :=
  ⟨⟨fun t => H (t,z),H.continuous.comp (continuous_id.prodMk continuous_const)⟩,h₀ z,h₁ z⟩

theorem moving (v : Dual M x) :
    Along F p (fun z => parallel F (.mk (route x p H h₀ h₁ z)) v) := by
  let g : C(Z,Total F) := ContinuousMap.const Z ⟨x,v⟩
  have he : ∀ z, H (0,z) = (g z).base := h₀
  let L := (covering F).liftHomotopy H g he
  have hp y : (L y).base = H y := congrFun ((covering F).liftHomotopy_lifts H g he) y
  have hc z : L (1,z) = ⟨p z,parallel F (.mk (route x p H h₀ h₁ z)) v⟩ := by
    let γ := route x p H h₀ h₁ z
    obtain ⟨w,hw,ha,hb⟩ := path F γ v
    let q := fun t => L (t,z)
    have hq : Continuous q := L.continuous.comp (continuous_id.prodMk continuous_const)
    have hz : q 0 = lift (F := F) γ w 0 :=
      ((covering F).liftHomotopy_zero H g he z).trans (Total.mk.injEq .. |>.mpr ⟨γ.source.symm,ha.symm⟩)
    have hu := (covering F).eq_of_comp_eq hq ((along_iff ..).mp ⟨hw,γ.continuous⟩)
      (funext fun t => hp (t,z)) 0 hz
    exact (congrFun hu 1).trans (Total.mk.injEq .. |>.mpr ⟨γ.target,hb⟩)
  have hl : Continuous (fun z => L (1,z)) := L.continuous.comp (continuous_const.prodMk continuous_id)
  rw [funext hc] at hl
  exact ((along_iff ..).mpr hl).1

theorem framing {r : ℕ} (A : SharpLN.LN.Space r ≃ₗ[ℂ] Dual M x)
    (ha : ∀ z, H (0,z) = x) (hb : ∀ z, H (1,z) = p z) :
    ∃ a : ∀ z, SharpLN.LN.Space r ≃ₗ[ℂ] Dual M (p z),
      ∀ v, Along F p (fun z => a z v) :=
  ⟨fun z => A.trans (parallel F (.mk (route x p H ha hb z))),fun v => moving F x p H ha hb (A v)⟩

end mLift

/-!
## Pointwise frames on the faces of a semialgebraic triangulation
-/

section mFrame

open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
open SharpLN.LN
variable (C : Chart M) (s : C.Pieces)

abbrev ambient := RealSpace (Descent.size 2 C.n C.Q.a)
abbrev base := Etale.base (C.part s) 2
def place (z : ambient C) := C.enter s (Grid.join z)

theorem place_cont : ContinuousOn (place C s) (base C s) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let p := Etale.proj (C.part s) (show base C s ⊆ base C s from Subset.rfl)
  have hp : Continuous (Subtype.val ∘ p) := continuous_subtype_val.comp (Etale.proj_cont ..)
  exact (C.enter_cont s).comp_continuous hp fun x => C.part_sub s (p x).prop

variable {F : Connection M} {W : Set (ambient C)} (hi : W ⊆ base C s)

def vector (w : ∀ z : W, Dual M (place C s z.val)) : ambient C → Space C.r :=
  fun x => if h : x ∈ W then C.vector _ (w ⟨x,h⟩) else 0

theorem vector_eq (w : ∀ z : W, Dual M (place C s z.val)) (x : W) :
    vector C s w x.val = C.vector _ (w x) := dite_eq_left x.prop

include hi in
theorem defined_vector (hg : Descent.GraphsOn (C.part s) (C.system F s).localMatrix 1)
    (hs : Stokes.Description.Described (· ∈ W)) {w : ∀ z : W, Dual M (place C s z.val)}
    (hw : Along F (fun x : W => place C s x.val) w) :
    Converse.Def Boxes.Leaves (Cycles.mapGraph W (Grid.split ∘ vector C s w)) := by
  apply Etale.principal_vector hg hs Subset.rfl (fun x hx => ⟨hi hx,by simp⟩)
  let p := Etale.proj (C.part s) hi
  have hp : Continuous (Subtype.val ∘ p) := continuous_subtype_val.comp (Etale.proj_cont ..)
  simp only [vector_eq]
  exact C.germs s _ hp (fun x => (p x).prop) w hw

theorem meshHomotopy {m : ℕ} {B : Set (RealSpace m)} {Z : Type} [TopologicalSpace Z]
    (T : Etale.Mesh B B) (L : T.Label) (x : T.side L) {f : RealSpace m → Z}
    (hf : ContinuousOn f B) : ∃ H : C(unitInterval × ↥(T.side L),Z),
      (∀ y, H (0,y) = f x.val) ∧ (∀ y, H (1,y) = f y.val) := by
  let i : C(↥(T.side L),↥(T.region L L)) := ⟨fun y => ⟨y.val,.inl y.prop⟩,continuous_subtype_val.subtype_mk _⟩
  obtain ⟨J,h₀,h₁,_⟩ := T.contraction L L (i x) x.prop le_rfl
  let p : C(↥(B),Z) := ⟨_,continuousOn_iff_continuous_domRestrict.mp (hf)⟩
  let H : C(unitInterval × ↥(T.side L),Z) :=
    ⟨fun z => p (J (z.1,i z.2)),p.continuous.comp (J.continuous.comp (continuous_fst.prodMk (i.continuous.comp continuous_snd)))⟩
  let q := fun y : T.side L => f y.val
  have ha y : H (0,y) = q x := congrArg p (h₀ (i y))
  have hb y : H (1,y) = q y := congrArg p (h₁ (i y))
  exact ⟨H,ha,hb⟩

variable [AlgebraicGeometry.Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
theorem frame (F : Connection M) (T : Etale.Mesh (base C s) (base C s))
    (L : T.Label) (x : T.side L) :
    ∃ a : ∀ z : T.side L, Space C.r ≃ₗ[ℂ] Dual M (place C s z.val),
      ∀ v, Along F (fun z : T.side L => place C s z.val) (fun z => a z v) := by
  let q := fun y : T.side L => place C s y.val
  obtain ⟨H,ha,hb⟩ := meshHomotopy T L x (place_cont C s)
  let A := (C.linear (q x) (C.mem ..)).symm
  exact framing F (q x) q H A ha hb

end mFrame

end
end SharpPeriods.RationalMorphism
