module

public import PeriodAlgebraicBundle.Frames

@[expose] public section

/-! # Coordinate neighborhoods on the scheme of complex points -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Chart
open SharpLN.LN Variation.SmoothBase
open scoped AlgebraicGeometry AffineRings Schemes

variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M)

variable (s : C.Pieces) (D : (C.part s).Disc) (b : ℝ)

def region : Set (Schemes.Point X) :=
  {x | x ∈ Op.locus C.U ∧ C.loc x ∈ (C.part s).part ∩ Etale.window D b}

theorem open_region : IsOpen (C.region s D b) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hv := (C.part s).isOpen.inter (Etale.window_open D b)
  filter_upwards [(Op.open_locus C.U).mem_nhds hx.1,(C.loc_cont hx.1)
    (hv.mem_nhds ⟨hx.2.1.1,hx.2.2⟩)] with y hy hz
  exact ⟨hy,⟨hz.1,(C.loc_mem hy).2⟩,hz.2⟩

theorem center_region (hb : 0 < b) : C.enter s D.center ∈ C.region s D b := by
  refine ⟨C.mem s _,?_⟩
  rw [loc_enter _ _ (C.part_sub s D.inside)]
  exact ⟨D.inside,Etale.window_center D hb⟩

def coord := Etale.input D ∘ C.loc

theorem coord_eq {x : Schemes.Point X} (hx : x ∈ Op.locus C.U) (i : Fin C.n) :
    C.coord s D x i = Op.value C.U (C.t i) x - (C.part s).u D.center i := by
  change C.Q.map C.t (C.loc x) (i.castAdd C.Q.a) - _ = _
  rw [loc_char C hx,C.Q.maps,Fin.append_left,comp_apply,Op.value_eq _ _ hx]

theorem inverse {x : Schemes.Point X} (hx : x ∈ C.region s D b) : C.path s D (C.coord s D x) = x := by
  rw [path,coord,comp_apply,comp_apply,Etale.back_input D hx.2.1 hx.2.2.1,enter_loc C s hx.1]

theorem coord_probe {l : ℕ} {p : Space l → Schemes.Point X} {x : Space l} (hp : Probe p x)
    (hx : p x ∈ Op.locus C.U) : AnalyticAt ℂ (C.coord s D ∘ p) x ∧
      ∀ i v, fderiv ℂ (C.coord s D ∘ p) x v i = Probe.rate C.U p x v (C.t i) := by
  have he (i) : (fun z => C.coord s D (p z) i) =ᶠ[𝓝 x] (fun z => Op.value C.U (C.t i) (p z) - (C.part s).u D.center i) :=
    (hp.continuous.eventually ((Op.open_locus C.U).eventually_mem hx)).mono (fun _ hy => C.coord_eq s D hy i)
  have ha : AnalyticAt ℂ (C.coord s D ∘ p) x :=
    analyticAt_pi_iff.mpr fun i => ((hp.analytic _ hx _).sub analyticAt_const).congr (he i).symm
  refine ⟨ha,fun i v => ?_⟩
  have h := (ContinuousLinearMap.proj i : Space C.n →L[ℂ] ℂ).hasFDerivAt.comp x ha.differentiableAt.hasFDerivAt
  have e : fderiv ℂ (fun z => C.coord s D (p z) i) x v = fderiv ℂ (C.coord s D ∘ p) x v i :=
    DFunLike.congr_fun h.fderiv v
  rw [← e,(he i).fderiv_eq]
  exact DFunLike.congr_fun ((hp.analytic _ hx _).differentiableAt.hasFDerivAt.sub_const _).fderiv v

end SharpPeriods.AlgebraicBundle.Chart


end

/-! ## A solution on an étale ball is an intrinsic horizontal section -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Chart
open SharpLN.LN Variation.SmoothBase
open scoped AlgebraicGeometry AffineRings Schemes

variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M)

open Metric
variable (s : C.Pieces) (D : (C.part s).Disc) {F : Connection M} {b : ℝ}
    {f : Space C.n → Space C.r}

def push (f : Space C.n → Space C.r) : DualSection M :=
  fun x => if h : x ∈ Op.locus C.U then Dual.extend C.U h C.basis (f (C.coord s D x)) else 0

theorem push_vec (f : Space C.n → Space C.r) {x : Schemes.Point X} (hx : x ∈ Op.locus C.U) :
    C.vector x (C.push s D f x) = f (C.coord s D x) := by
  rw [push,dite_eq_left hx]
  exact Dual.vec_extend C.U hx _ _

theorem inFrame {l : ℕ} (p : Space l → Schemes.Point X) (x : Space l) (hp : Probe p x)
    (hx : p x ∈ C.region s D b) (hf : SharpPeriods.Horizontal.Section (ball 0 b)
      (Etale.coeff D (C.system F s).localMatrix) f) (v : Space l) :
    Equation.InFrame F C (C.push s D f) p x v := by
  intro j
  let u := C.coord s D ∘ p
  have hu : u x ∈ ball 0 b := hx.2.2.2
  obtain ⟨ha,hr⟩ := C.coord_probe s D hp hx.1
  have hz : Etale.back D (u x) = C.loc (p x) := Etale.back_input D hx.2.1 hx.2.2.1
  have ep : Equation.read (C.push s D f) C.U p (C.frame j) =ᶠ[𝓝 x] (fun y => f y j) ∘ u :=
    (hp.continuous.eventually ((Op.open_locus _).eventually_mem hx.1)).mono fun y hy =>
      congrFun (C.push_vec s D f hy) j
  have h := hf.1 j _ hu
  refine ⟨(h.comp ha).congr ep.symm,?_⟩
  rw [ep.fderiv_eq,fderiv_comp x h.differentiableAt ha.differentiableAt,ContinuousLinearMap.comp_apply,
    SharpPeriods.Horizontal.differential]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (hr i v) ?_
  have he := congrFun (hf.2 i (u x) hu) j
  let a := (F.affine C.U).apply (C.d i) (C.frame j)
  let g := C.push s D f
  have hy := Dual.coordinates (g (p x)) C.U hx.1 C.basis a
  change (g (p x)).eval a = ∑ k, Op.value C.U (C.matrix F i j k) (p x) * C.vector _ (g (p x)) k at hy
  have hw : C.vector _ (g (p x)) = f (u x) := C.push_vec s D f hx.1
  rw [hw] at hy
  change _ = (g (p x)).eval a
  rw [hy]
  refine he.trans ?_
  change ∑ k, (C.system F s).localMatrix i (Etale.back D (u x)) j k * f (u x) k = _
  rw [hz]
  simp only [C.eval_matrix F s (C.loc_mem hx.1),C.enter_loc s hx.1]

theorem horizontal (h : SharpPeriods.Horizontal.Section (ball 0 b) (Etale.coeff D (C.system F s).localMatrix) f) :
    Horizontal F (C.region s D b) (C.push s D f) :=
  Equation.horizontal (fun p x hp hx => ⟨C,hx.1,C.inFrame s D p x hp hx h⟩)

end SharpPeriods.AlgebraicBundle.Chart


end

/-! ## Uniqueness of horizontal germs on the scheme -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Chart
open SharpLN.LN Variation.SmoothBase
open scoped AlgebraicGeometry AffineRings Schemes

variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M)

open Metric
variable (x : Schemes.Point X) (hx : x ∈ Op.locus C.U)

def chosen : C.Pieces := sheet C.full ⟨C.loc x,C.loc_mem hx⟩

theorem inside_chosen : C.loc x ∈ (C.part (C.chosen x hx)).part := by
  rw [part_eq]
  exact mem_connectedComponentIn (C.loc_mem hx)

include hx in
theorem near (O : Set (Schemes.Point X)) (hO : O ∈ 𝓝 x) :
    ∃ (s : C.Pieces) (D : (C.part s).Disc) (b : ℝ),
      0 < b ∧ ball 0 b ⊆ Etale.zone D ∧ C.path s D 0 = x ∧
        MapsTo (C.path s D) (ball 0 b) O ∧ x ∈ C.region s D b ∧ C.region s D b ⊆ O := by
  let s := C.chosen x hx
  obtain ⟨D,hD⟩ := (C.part s).disc_exists (C.inside_chosen x hx)
  have h : C.enter s D.center = x := by rw [hD,C.enter_loc s hx]
  have he : C.path s D 0 = x := by rw [path,comp_apply,Etale.back_zero D D.inside,h]
  have hn : Etale.zone D ∩ (C.path s D ⁻¹' O) ∈ 𝓝 0 :=
    inter_mem ((Etale.zone_open D).mem_nhds (Etale.zone_zero D))
      (C.path_cont s D (Etale.zone_zero D) (he.symm ▸ hO))
  obtain ⟨b,hb,ht⟩ := Metric.mem_nhds_iff.mp hn
  have hi : MapsTo (C.path s D) (ball 0 b) O := fun _ hz => (ht hz).2
  refine ⟨s,D,b,hb,ht.trans inter_subset_left,he,hi,h ▸ C.center_region s D b hb,fun z hz => ?_⟩
  rw [← C.inverse s D b hz]
  exact hi hz.2.2.2

include hx in
theorem unique {F : Connection M} {g u : DualSection M} {O V : Set (Schemes.Point X)}
    (ho : O ∈ 𝓝 x) (hv : V ∈ 𝓝 x) (hg : Horizontal F O g) (hu : Horizontal F V u) (he : g x = u x) :
    ∀ᶠ y in 𝓝 x, g y = u y := by
  obtain ⟨s,D,b,hb,hi,e,hm,hx',_⟩ := C.near x hx _ (inter_mem ho hv)
  have hc := Etale.connection D (C.regular F s) hb hi
  have hg' := C.on_ball s hg D b hi (fun _ h => (hm h).1)
  have hu' := C.on_ball s hu D b hi (fun _ h => (hm h).2)
  have hy := hc.unique hg' hu' (by
    change C.vector (C.path s D 0) (g _) = C.vector (C.path s D 0) (u _)
    rw [e,he])
  filter_upwards [(C.open_region s D b).mem_nhds hx'] with y h
  have hr := hy (show C.coord s D y ∈ ball 0 b from h.2.2.2)
  change C.vector (C.path s D (C.coord s D y)) (g _) = C.vector (C.path s D (C.coord s D y)) (u _) at hr
  rw [C.inverse s D b h] at hr
  exact Dual.injective C.U h.1 C.basis hr

end SharpPeriods.AlgebraicBundle.Chart


end

/-! ## Local horizontal sections through every functional -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle
open SharpLN.LN AlgebraicGeometry
open scoped Schemes AlgebraicGeometry

variable {X : Schemes.Space} {M : X.left.Modules}

open Metric Matrix

def Chart.linear (C : Chart M) (x : Schemes.Point X) (hx : x ∈ Op.locus C.U) :
    Dual M x ≃ₗ[ℂ] Space C.r where
  __ := Dual.equiv C.U hx C.basis
  map_add' a b := by
    funext i
    change (a+b).eval (C.frame i) = a.eval (C.frame i) + b.eval (C.frame i)
    simp only [Dual.eq_germ _ _ hx,LinearMap.add_apply]
  map_smul' a b := by
    funext i
    change (a • b).eval (C.frame i) = a • b.eval (C.frame i)
    simp only [Dual.eq_germ _ _ hx,LinearMap.smul_apply]

structure Local (F : Connection M) where
  O : Set (Schemes.Point X)
  opened : IsOpen O
  r : ℕ
  family : Space r → DualSection M
  flat : ∀ c, Horizontal F O (family c)
  basis : ∀ x ∈ O, Space r ≃ₗ[ℂ] Dual M x
  eqn : ∀ x h c, basis x h c = family c x

variable (F : Connection M) (C : Chart M) (p : Schemes.Point X) (hp : p ∈ Op.locus C.U)

include hp in
theorem Chart.solutions {O : Set (Schemes.Point X)} (ho : O ∈ 𝓝 p) :
    ∃ D : Local F, p ∈ D.O ∧ D.O ⊆ O := by
  obtain ⟨s,D,b,hb,hi,_,_,hx,he⟩ := C.near p hp O ho
  have hc := Etale.connection D (C.regular F s) hb hi
  obtain ⟨Y,hY⟩ := hc.fundamental
  let B := C.region s D b
  let f := fun v : Space C.r => C.push s D (fun z => Y z *ᵥ v)
  have hu (x : Schemes.Point X) (h : x ∈ B) : IsUnit (Y (C.coord s D x)) := hc.invertible hY _ h.2.2.2
  let e (x : Schemes.Point X) (h : x ∈ B) :=
    LinearEquiv.ofInjectiveEndo (Y (C.coord s D x)).mulVecLin (Matrix.mulVec_injective_iff_isUnit.mpr (hu x h))
  refine ⟨⟨B,C.open_region s D b,C.r,f,fun c => C.horizontal s D (hY.apply c),
    fun x h => (e x h).trans (C.linear x h.1).symm,?_⟩,hx,he⟩
  intro x h c
  apply (C.linear x h.1).injective
  rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact (C.push_vec s D (fun z => Y z *ᵥ c) h.1).symm

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem neighborhood (M : X.left.Modules) [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    (p : Schemes.Point X) : ∃ C : Chart M, p ∈ Op.locus C.U := by
  obtain ⟨C,h,_⟩ := shrink M ⊤ (Schemes.origin p) (by trivial)
  exact ⟨C,h⟩

theorem solutions {O : Set (Schemes.Point X)} (ho : O ∈ 𝓝 p) :
    ∃ D : Local F, p ∈ D.O ∧ D.O ⊆ O := by
  obtain ⟨C,h⟩ := neighborhood M p
  exact C.solutions F p h ho

theorem unique {g u : DualSection M} {O V : Set (Schemes.Point X)}
    (ho : O ∈ 𝓝 p) (hv : V ∈ 𝓝 p) (hg : Horizontal F O g) (hu : Horizontal F V u) (he : g p = u p) :
    ∀ᶠ y in 𝓝 p, g y = u y := by
  obtain ⟨C,h⟩ := neighborhood M p
  exact C.unique p h ho hv hg hu he

end SharpPeriods.AlgebraicBundle
