module

public import PeriodAlgebraicBundle.Connection
public import PeriodAlgebraicBundle.Fields

@[expose] public section

/-! # Linearity of evaluation on the affine site -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle
open SharpLN.LN AlgebraicGeometry
open scoped Schemes AlgebraicGeometry

variable {X : Schemes.Space} {M : X.left.Modules}

namespace Dual

variable {x : Schemes.Point X} (a : Dual M x) {O : X.left.Opens}

def evalMap (O : X.left.Opens) : Γ(M,O) →+ ℂ where
  toFun := a.eval
  map_zero' := by simp [eval]
  map_add' u v := by
    by_cases h : Schemes.origin x ∈ O
    · simp only [eq_germ _ _ h,map_add]
    simp only [eval,dite_eq_right h,add_zero]

theorem add (u v : Γ(M,O)) : a.eval (u+v) = a.eval u + a.eval v := map_add (evalMap a O) _ _

theorem zero : a.eval (0 : Γ(M,O)) = 0 := map_zero (evalMap a O)

theorem mul {U : Op X} (r : Op.ring U) (s : Op.sections U M) :
    a.eval (r • s) = Op.value U r x * a.eval s := by
  by_cases h : Schemes.origin x ∈ U.val
  · rw [eq_germ _ _ h,eq_germ _ _ h,Stalk.germ_smul,map_smulₛₗ,smul_eq_mul,Stalk.char_germ x U h]
  simp only [eval,dite_eq_right h,mul_zero]

end Dual

end SharpPeriods.AlgebraicBundle


end

/-! ## The horizontal equation tested on local sections -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Equation
open SharpLN.LN AlgebraicGeometry
open scoped Schemes AlgebraicGeometry

variable {X : Schemes.Space} {M : X.left.Modules}

variable (F : Connection M) (g : DualSection M) (U : Op X)
    {n : ℕ} (p : Space n → Schemes.Point X) (x v : Space n) (δ : Derivation ℂ (Op.ring U) (Op.ring U))

def read (a : Op.sections U M) (z : Space n) := (g (p z)).eval a

def Good (a : Op.sections U M) :=
  AnalyticAt ℂ (read g U p a) x ∧ fderiv ℂ (read g U p a) x v = read g U p ((F.affine U).apply δ a) x

def moduleOf (hp : Probe p x) (hx : p x ∈ Op.locus U) (hv : Tangent U p x v δ) :
    Submodule (Op.ring U) (Op.sections U M) where
  carrier := {a | Good F g U p x v δ a}
  zero_mem' := by
    have h : read g U p 0 = fun _ => 0 := funext fun _ => Dual.zero _
    simp only [mem_ofPred_eq,Good,map_zero,h,fderiv_const_apply]
    exact ⟨analyticAt_const,rfl⟩
  add_mem' := by
    intro a b ha hb
    have h (a b) : read g U p (a+b) = read g U p a + read g U p b := funext fun _ => Dual.add _ _ _
    rw [mem_ofPred_eq,Good,h,map_add,h,fderiv_add ha.1.differentiableAt hb.1.differentiableAt]
    exact ⟨ha.1.add hb.1,congrArg₂ (· + ·) ha.2 hb.2⟩
  smul_mem' := by
    intro b a ha
    have h (b a) : read g U p (b • a) = (Op.value U b ∘ p) * read g U p a := funext fun _ => Dual.mul _ _ _
    have hb := hp.analytic U hx b
    rw [mem_ofPred_eq,Good,h,(F.affine U).leibniz,fderiv_mul hb.differentiableAt ha.1.differentiableAt]
    refine ⟨hb.mul ha.1,?_⟩
    change Op.value U b (p x) * fderiv ℂ (read g U p a) x v +
      read g U p a x * fderiv ℂ (Op.value U b ∘ p) x v = _
    rw [ha.2,hv]
    unfold read
    rw [Dual.add,Dual.mul (U := U),Dual.mul (U := U)]
    ac_rfl

theorem restrict (hp : Probe p x) (V : Op X) (h : V ≤ U) (hx : p x ∈ Op.locus V) (a : Op.sections U M) :
    read g V p (Stalk.cut M (show V.val ≤ U.val from h) a) =ᶠ[𝓝 x] read g U p a :=
  (hp.continuous.eventually ((Op.open_locus V).eventually_mem hx)).mono (fun _ hy => Dual.restrict _ _ hy a)

theorem of_restrict (hp : Probe p x) (V : Op X) (h : V ≤ U) (hx : p x ∈ Op.locus V)
    (θ : Derivation ℂ (Op.ring V) (Op.ring V)) (hr : FormalConnection.Related (Op.res U V h) δ θ)
    (a : Op.sections U M) (ha : Good F g V p x v θ (Stalk.cut M (show V.val ≤ U.val from h) a)) :
    Good F g U p x v δ a := by
  have e := restrict g U p x hp V h hx a
  refine ⟨ha.1.congr e,?_⟩
  rw [← e.fderiv_eq,ha.2,← F.res h hr]
  exact (restrict g U p x hp V h hx _).self_of_nhds

end SharpPeriods.AlgebraicBundle.Equation


end

/-! ## Contracting a frame equation with tangent vectors -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Equation
open SharpLN.LN AlgebraicGeometry
open scoped Schemes AlgebraicGeometry

variable {X : Schemes.Space} {M : X.left.Modules}

variable (F : Connection M) (C : Chart M) (V : Op X) (h : V ≤ C.U)
    (δ : Derivation ℂ (Op.ring V) (Op.ring V))

/-- The connection on a smaller affine open is determined in all directions,
including fields which do not extend to the larger open. -/
theorem contract (a : C.sections) :
    (F.affine V).apply δ (Stalk.cut M (show V.val ≤ C.U.val from h) a) =
      ∑ i, δ (Op.res C.U V h (C.t i)) • Stalk.cut M (show V.val ≤ C.U.val from h) ((F.affine C.U).apply (C.d i) a) := by
  conv_lhs => rw [Fields.expand (Op.coordinates _ _ h C.coordinates) δ]
  simp only [map_sum,comp_apply,map_smul,AddMonoidHom.finsetSum_apply,AddMonoidHom.smul_apply]
  exact Finset.sum_congr rfl (fun i _ => congrArg (_ • ·) (F.res h (Op.related _ _ h _) _).symm)

variable {n : ℕ} {p : Space n → Schemes.Point X} {x v : Space n} (hp : Probe p x) (g : DualSection M)

def InFrame (p : Space n → Schemes.Point X) (x v : Space n) :=
  ∀ j, AnalyticAt ℂ (read g C.U p (C.frame j)) x ∧
    fderiv ℂ (read g C.U p (C.frame j)) x v =
      ∑ i, Probe.rate C.U p x v (C.t i) * read g C.U p ((F.affine C.U).apply (C.d i) (C.frame j)) x

include hp h in
theorem on_smaller (hv : p x ∈ Op.locus V) (hδ : Tangent V p x v δ) (he : InFrame F C g p x v)
    (w : Op.sections V M) : Good F g V p x v δ w := by
  let K := moduleOf F g V p x v δ hp hv hδ
  change w ∈ K
  let k : V.val ≤ C.U.val := h
  have hk : Submodule.span (Op.ring V) (range (C.basis.frame k)) ≤ K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change Good F g V p x v δ (C.basis.frame k j)
    have ec : Stalk.cut M k (C.frame j) = C.basis.frame k j := C.basis.res le_rfl k j
    rw [← ec]
    have e := restrict g C.U p x hp V h hv (C.frame j)
    refine ⟨(he j).1.congr e.symm,?_⟩
    rw [e.fderiv_eq,(he j).2,contract F C V h δ]
    change _ = (g (p x)).eval _
    rw [Dual.linear _ _ hv]
    refine Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) ?_ ?_
    · exact (hp.restrict C.U v V h hv _).symm.trans (hδ _)
    exact (Dual.restrict (g (p x)) k hv _).symm
  exact hk ((C.basis.frame k).mem_span w)

end SharpPeriods.AlgebraicBundle.Equation


end

/-! ## One frame at every point tests horizontality -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Equation
open SharpLN.LN AlgebraicGeometry
open scoped Schemes AlgebraicGeometry

variable {X : Schemes.Space} {M : X.left.Modules}

variable {F : Connection M} {C : Chart M} {g : DualSection M}
    {n : ℕ} {p : Space n → Schemes.Point X} {x v : Space n}

theorem transfer (hh : InFrame F C g p x v) (hp : Probe p x) (hc : p x ∈ Op.locus C.U)
    (U : Op X) (hu : p x ∈ Op.locus U) (δ : Derivation ℂ (Op.ring U) (Op.ring U))
    (hv : Tangent U p x v δ) (w : Op.sections U M) : Good F g U p x v δ w := by
  obtain ⟨V,hy,h⟩ := Op.neighborhood (U.val ⊓ C.U.val) (Schemes.origin (p x)) ⟨hu,hc⟩
  have hU : V ≤ U := h.trans inf_le_left
  have hC : V ≤ C.U := h.trans inf_le_right
  let θ := Op.prolong U V hU δ
  have e := Op.related U V hU δ
  refine of_restrict F g U p x v δ hp V hU hy θ e _ ?_
  exact on_smaller F C V hC θ hp g hy (hv.prolong hp V hU hy e) hh _

theorem horizontal {O : Set (Schemes.Point X)}
    (h : ∀ {l : ℕ} (p : Space l → Schemes.Point X) x, Probe p x → p x ∈ O →
      ∃ C : Chart M, p x ∈ Op.locus C.U ∧ ∀ v, InFrame F C g p x v) : Horizontal F O g := by
  constructor
  · intro _ p x hp hx U hu w
    obtain ⟨C,hc,he⟩ := h p x hp hx
    exact (transfer (he 0) hp hc U hu 0 (Tangent.zero hu) w).1
  intro _ p x hp hx U hu v δ hd w
  obtain ⟨C,hc,he⟩ := h p x hp hx
  exact (transfer (he v) hp hc U hu δ hd w).2

end SharpPeriods.AlgebraicBundle.Equation
