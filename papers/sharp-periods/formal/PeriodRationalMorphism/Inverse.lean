module

public import PeriodRationalSections.Theorem
public import PeriodRationalTransport.Theorem

@[expose] public section

/-!
# Derivatives of horizontal solutions in local coordinates
-/

namespace SharpPeriods.RationalMorphism

open Set Function Filter AlgebraicBundle RationalEtale RationalTransport

set_option autoImplicit false

noncomputable section

/-!
## Intrinsic inverse charts on a smooth scheme
-/

section mInverse

open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}

variable (C : Chart M)

theorem value (U : Op X) (x : Pt (Op.ring U)) (a : Op.ring U) : Op.value U a (Op.point U x) = x a := by
  rw [Op.value_eq _ _ (Op.mem ..),Op.char_point]

theorem inverse (x : Pt C.ring) : Nonempty (RationalSections.Local C.t x) := by
  let p := Op.point C.U
  let z := coords C.t x
  obtain ⟨s,D,b,hb,hi,he,_,hx,_⟩ := C.near (p x) (Op.mem ..) univ univ_mem
  have hf {y} (hy : y ∈ Etale.zone D) : C.coord s D (C.path s D y) = y := by
    rw [Chart.coord,Chart.path,comp_apply,comp_apply,C.loc_enter s (C.part_sub s (Etale.back_into D hy))]
    exact Etale.input_back D hy
  have ha (i) : (C.part s).u D.center i = z i := by
    have h := congrFun (hf (Etale.zone_zero D)) i
    rw [he,C.coord_eq s D (Op.mem _ x),value] at h
    exact (sub_eq_zero.mp h).symm
  have hc (w : Pt C.ring) : C.coord s D (p w) = coords C.t w - z := by
    funext i
    rw [C.coord_eq s D (Op.mem _ w),value,ha]
    rfl
  let g := fun y => Op.char C.U (show C.path s D (y-z) ∈ Op.locus C.U from C.mem s _)
  have hp (y) : p (g y) = C.path s D (y-z) := Op.point_char _ _
  have hm : g z = x := (Op.embedding C.U).injective (by change p (g z) = p x; rw [hp,sub_self,he])
  refine ⟨⟨g,hm,?_,?_,?_⟩⟩
  · intro a
    have hd : AnalyticAt ℂ (fun y => y-z) z := analyticAt_id.sub analyticAt_const
    have hv := (C.probe s D (Etale.zone_zero D)).analytic C.U (C.mem s _) a
    rw [← sub_self z] at hv
    apply (hv.comp (f := fun y => y-z) hd).congr
    exact Eventually.of_forall fun y => Op.value_eq _ _ (C.mem s _)
  · have h : ∀ᶠ y in 𝓝 z, y-z ∈ Etale.zone D :=
      (continuous_id.sub continuous_const).continuousAt.eventually
        ((Etale.zone_open D).eventually_mem (by change z-z ∈ _; rw [sub_self]; exact Etale.zone_zero _))
    filter_upwards [h] with y hy
    have h' : coords C.t (g y) - z = y-z := by rw [← hc,hp,hf hy]
    exact sub_left_injective h'
  filter_upwards [(Op.embedding C.U).continuous.continuousAt.eventually
    ((C.open_region s D b).eventually_mem hx)] with w hw
  apply (Op.embedding C.U).injective
  change p (g (coords C.t w)) = p w
  rw [hp,← hc,C.inverse s D b hw]

end mInverse

/-!
## Derivatives of horizontal solutions in local coordinates
-/

section mProbe

open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
variable (C : Chart M) {x : Pt C.ring} (u : RationalSections.Local C.t x)

def track := Op.point C.U ∘ u.g

theorem center : track C u (coords C.t x) = Op.point C.U x := by rw [track,comp_apply,u.center]

theorem read_track (a : C.ring) : Op.value C.U a ∘ track C u = fun y => u.g y a :=
  funext fun y => value _ (u.g y) a

theorem probe : Probe (track C u) (coords C.t x) := by
  refine check_probe C.U _ _ (Op.mem ..) ?_ (fun a => by rw [read_track]; exact u.analytic a)
  rw [ContinuousAt,center]
  exact (Op.embedding C.U).continuous.continuousAt.tendsto.comp u.tendsto

theorem tangent (i : Fin C.n) : Tangent C.U (track C u) (coords C.t x) (Pi.single i 1) (C.d i) := by
  intro a
  rw [read_track,center,value]
  exact u.regular C.coordinates i a

def read (w : DualSection M) (j : Fin C.r) (y : Pt C.ring) :=
  C.vector _ (w (Op.point C.U y)) j

variable {F : Connection M} {O : Set (Schemes.Point X)} {w : DualSection M}

theorem equation (hw : AlgebraicBundle.Horizontal F O w) (hx : Op.point C.U x ∈ O) (j : Fin C.r) :
    AnalyticAt ℂ (read C w j ∘ u.g) (coords C.t x) ∧
      ∀ i, u.slope i (read C w j) = ∑ k, x (C.matrix F i j k) * read C w k x := by
  have ho : track C u (coords C.t x) ∈ O := by rw [center]; exact hx
  have hp := probe C u
  refine ⟨hw.analytic _ _ hp ho C.U (Op.mem ..) _,fun i => ?_⟩
  have hr := hw.rule _ _ hp ho C.U (Op.mem ..) _ _ (tangent C u i) (C.frame j)
  rw [center,Dual.coordinates _ _ (Op.mem _ x) C.basis] at hr
  simp only [value] at hr
  exact hr

end mProbe

end
end SharpPeriods.RationalMorphism
