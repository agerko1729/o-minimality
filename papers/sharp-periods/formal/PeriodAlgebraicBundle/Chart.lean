module

public import PeriodAlgebraicBundle.Atlas

@[expose] public section

/-! # Complex coordinates in each chart -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle

open scoped Schemes AffineRings

namespace Op

variable {X : Schemes.Space} (U : Op X)

theorem continuous (a : ring U) {x : Schemes.Point X} (hx : x ∈ locus U) : ContinuousAt (value U a) x := by
  have e : value U a ∘ point U = fun p => p a := by
    funext p
    rw [comp_apply,value_eq _ _ (mem U p),char_point]
  have h : Continuous (value U a ∘ point U) := e.symm ▸ AffineRings.continuous_eval a
  have hp := h.continuousAt (x := char U hx)
  rw [ContinuousAt,comp_apply,point_char,← tendsto_map'_iff,(embedding U).map_nhds_eq,point_char] at hp
  exact hp

end Op

namespace Chart

open SharpLN.LN Variation.SmoothBase
open scoped AlgebraicGeometry AffineRings Schemes

variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M)

abbrev ring := Op.ring C.U
abbrev sections := Op.sections C.U M
abbrev r := C.basis.r
abbrev frame : Module.Basis (Fin C.r) C.ring C.sections := C.basis.frame le_rfl
abbrev Ambient := Space (C.n+C.Q.a)

def full := patch C.Q C.t
abbrev Pieces := Sheet C.full

theorem closed : IsClosed C.full.part := AlgebraicBundle.closed C.Q C.t C.coordinates
theorem described : General.Semialgebraic C.full := signs C.Q C.t
instance : Finite C.Pieces := (decomposition C.full C.described).1

variable (s : C.Pieces)

def part := restrict C.full C.closed C.described s
theorem part_eq : (C.part s).part = s.val := restrict_eq ..
theorem part_signs : General.Semialgebraic (C.part s) := restrict_signs ..
def generic : Point.Component (C.part s) := component ..
theorem part_sub : (C.part s).part ⊆ C.full.part := by rw [part_eq]; exact s.sub C.full

def loc (x : Schemes.Point X) : C.Ambient := fun i => Op.value C.U (C.Q.gen i) x

theorem loc_char {x : Schemes.Point X} (hx : x ∈ Op.locus C.U) :
    C.loc x = C.Q.atChar (Op.char C.U hx) := funext fun i => Op.value_eq _ (C.Q.gen i) hx

theorem loc_mem {x : Schemes.Point X} (hx : x ∈ Op.locus C.U) : C.loc x ∈ C.full.part := by
  rw [loc_char _ hx]
  exact (all_points C.Q C.t C.coordinates _).mpr (C.Q.char_solves _)

theorem loc_value {x : Schemes.Point X} (hx : x ∈ Op.locus C.U) (a : C.ring) :
    val (C.Q.repr a) (C.loc x) = Op.value C.U a x := by
  rw [loc_char _ hx,Op.value_eq _ _ hx,C.Q.repr_char]

theorem loc_cont {x : Schemes.Point X} (hx : x ∈ Op.locus C.U) : ContinuousAt C.loc x :=
  continuousAt_pi.mpr (fun _ => Op.continuous _ _ hx)

def char (z : C.Ambient) : C.ring →ₐ[ℂ] ℂ :=
  if h : z ∈ C.full.part then (C.Q.exists_char ((all_points _ _ C.coordinates _).mp h)).choose
  else (C.Q.exists_char ((all_points _ _ C.coordinates _).mp
    (C.part_sub s (C.generic s).nonempty.choose_spec))).choose

theorem read_char {z : C.Ambient} (hz : z ∈ C.full.part) : C.Q.atChar (C.char s z) = z := by
  rw [char,dite_eq_left hz]
  exact (C.Q.exists_char ((all_points _ _ C.coordinates _).mp hz)).choose_spec

def enter := Op.point C.U ∘ C.char s

theorem mem (z : C.Ambient) : C.enter s z ∈ Op.locus C.U := Op.mem _ _

theorem loc_enter {z : C.Ambient} (hz : z ∈ C.full.part) : C.loc (C.enter s z) = z := by
  rw [loc_char C (C.mem s z)]
  change C.Q.atChar (Op.char C.U (Op.mem C.U _)) = _
  rw [Op.char_point,read_char C s hz]

theorem enter_loc {x : Schemes.Point X} (hx : x ∈ Op.locus C.U) : C.enter s (C.loc x) = x := by
  have eqn : C.char s (C.loc x) = Op.char C.U hx := by
    apply AlgHom.ext
    intro a
    rw [← C.Q.repr_char,read_char C s (C.loc_mem hx),loc_value _ hx,Op.value_eq _ _ hx]
  rw [enter,comp_apply,eqn,Op.point_char]

theorem enter_value {z : C.Ambient} (hz : z ∈ C.full.part) (a : C.ring) :
    Op.value C.U a (C.enter s z) = val (C.Q.repr a) z := by
  rw [← loc_value C (C.mem s z),loc_enter C s hz]

theorem enter_cont : ContinuousOn (C.enter s) C.full.part := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hc : Continuous (fun z : C.full.part => C.char s z.val) := by
    apply (AffineRings.continuous_iff _).mpr
    intro a
    have he (z : C.full.part) : C.char s z.val a = val (C.Q.repr a) z.val := by
      rw [← C.Q.repr_char,read_char C s z.property]
    simp_rw [he]
    exact (continuous_iff_continuousAt.mpr fun z => (poly_analytic _ z).continuousAt).comp continuous_subtype_val
  exact (Op.embedding C.U).continuous.comp hc

end Chart

end SharpPeriods.AlgebraicBundle


end

/-! ## Analytic tests in the affine site -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle

open SharpLN.LN
open scoped AlgebraicGeometry AffineRings Schemes

variable {X : Schemes.Space} (U V : Op X)

theorem fraction_near {x : Schemes.Point X} (hu : x ∈ Op.locus U) (hv : x ∈ Op.locus V) (a : Op.ring V) :
    ∃ b c : Op.ring U, Op.value U c x ≠ 0 ∧ Op.value V a =ᶠ[𝓝 x] Op.value U b / Op.value U c := by
  obtain ⟨f,hf,hx⟩ := U.property.exists_basicOpen_le (⟨Schemes.origin x,hv⟩ : V.val) hu
  let W := Op.basic U f
  have hU : W ≤ U := Op.basic_le U f
  have hV : W ≤ V := hf
  let _ := (Op.res U W hU).toRingHom.toAlgebra
  let _ : IsLocalization.Away f (Op.ring W) := U.property.isLocalization_basicOpen f
  obtain ⟨⟨b,c⟩,hc⟩ := IsLocalization.surj (Submonoid.powers f) (Op.res V W hV a)
  have h : IsUnit (Op.res U W hU c.val) := IsLocalization.map_units (Op.ring W) c
  have hn {y} (hy : y ∈ Op.locus W) : Op.value U c.val y ≠ 0 := by
    rw [← Op.value_res U W hU _ hy,Op.value_eq _ _ hy]
    exact (h.map (Op.char W hy)).ne_zero
  refine ⟨b,c.val,hn hx,?_⟩
  filter_upwards [(Op.open_locus W).mem_nhds hx] with y hy
  refine (eq_div_iff (hn hy)).mpr ?_
  rw [← Op.value_res V W hV a hy,← Op.value_res U W hU c.val hy,← Op.value_res U W hU b hy,
    Op.value_eq _ _ hy,Op.value_eq _ _ hy,Op.value_eq _ _ hy,← map_mul]
  exact congrArg (Op.char W hy) hc

variable {n : ℕ} (p : Space n → Schemes.Point X) (x : Space n)

/-- Regular functions test holomorphy of a map to the complex points. -/
structure Probe : Prop where
  continuous : ContinuousAt p x
  analytic : ∀ U : Op X, p x ∈ Op.locus U → ∀ a, AnalyticAt ℂ (Op.value U a ∘ p) x

theorem check_probe (hx : p x ∈ Op.locus U) (hc : ContinuousAt p x)
    (ha : ∀ a, AnalyticAt ℂ (Op.value U a ∘ p) x) : Probe p x := by
  refine ⟨hc,fun V hv a => ?_⟩
  obtain ⟨b,c,hn,e⟩ := fraction_near U V hx hv a
  exact ((ha b).div (ha c) hn).congr (hc.eventually e.symm)

def Tangent (v : Space n) (δ : Derivation ℂ (Op.ring U) (Op.ring U)) :=
  ∀ a, fderiv ℂ (Op.value U a ∘ p) x v = Op.value U (δ a) (p x)

end SharpPeriods.AlgebraicBundle


end

/-! ## The analytic inverse identifies the tangent fields -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Chart
open SharpLN.LN Variation.SmoothBase
open scoped AlgebraicGeometry AffineRings Schemes

variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M)

variable (s : C.Pieces)

def into := AlgebraicBundle.into C.Q (show (C.part s).eqs = C.Q.system C.t from rfl) (C.generic s)

theorem derivative {z : C.Ambient} (hz : z ∈ (C.part s).part) (a : C.ring) (i : Fin C.n) :
    Descent.partialAt (C.part s) (val (C.Q.repr a)) i z = val (C.Q.repr (C.d i a)) z := by
  let T := C.generic s
  have he : T.D.diff i (T.pol (C.Q.repr a)) = T.pol (C.Q.repr (C.d i a)) := by
    have eqs : (C.part s).eqs = C.Q.system C.t := rfl
    rw [← into_lift C.Q eqs T,AlgebraicBundle.diff C.Q C.coordinates eqs T,into_lift]
  have e := T.generic.eval_diff hz i (C.Q.repr a)
  change Descent.Eval T.pol z (T.D.diff i (T.pol (C.Q.repr a))) _ at e
  rw [he] at e
  exact Descent.Eval.equal (T.root hz) e (Descent.Eval.poly _)

variable (D : (C.part s).Disc)

def path := C.enter s ∘ Etale.back D

theorem path_value {z : Space C.n} (hz : z ∈ Etale.zone D) (a : C.ring) :
    Op.value C.U a ∘ C.path s D =ᶠ[𝓝 z] val (C.Q.repr a) ∘ Etale.back D :=
  ((Etale.zone_open D).eventually_mem hz).mono fun _ hx => C.enter_value s (C.part_sub s (Etale.back_into D hx)) a

theorem path_cont {z : Space C.n} (hz : z ∈ Etale.zone D) : ContinuousAt (C.path s D) z := by
  have h : MapsTo (Etale.back D) (Etale.zone D) C.full.part := fun _ hx => C.part_sub s (Etale.back_into D hx)
  exact ((C.enter_cont s _ (h hz)).comp (Etale.back_analytic D hz).continuousAt.continuousWithinAt h).continuousAt
    ((Etale.zone_open D).mem_nhds hz)

theorem probe {z : Space C.n} (hz : z ∈ Etale.zone D) : Probe (C.path s D) z := by
  refine check_probe C.U _ _ (C.mem s _) (C.path_cont s D hz) fun a => ?_
  exact ((poly_analytic _ _).comp (Etale.back_analytic D hz)).congr (C.path_value s D hz a).symm

theorem tangent {z : Space C.n} (hz : z ∈ Etale.zone D) (i : Fin C.n) :
    Tangent C.U (C.path s D) z (Pi.single i 1) (C.d i) := by
  intro a
  rw [(C.path_value s D hz a).fderiv_eq,Etale.pull_diff D hz (poly_analytic _ _).differentiableAt,
    C.derivative s (Etale.back_into D hz)]
  exact (C.path_value s D hz (C.d i a)).self_of_nhds.symm

end SharpPeriods.AlgebraicBundle.Chart
