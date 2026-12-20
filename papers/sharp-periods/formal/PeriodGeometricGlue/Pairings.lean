module

public import PeriodGeometricGlue.Probes

@[expose] public section

/-!
# Derivatives of pairings in free coordinates
-/

namespace SharpPeriods.GeometricGlue

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods ApparentPeriods

set_option autoImplicit false

noncomputable section

/-!
## Comparing the analytic and algebraic evaluations in a local model
-/

section gEval

open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
open SharpLN.LN RationalEtale
variable {S : Schemes.Space} {n : ℕ} {p : Space n → Schemes.Point S} {x v : Space n}
variable [Smooth S.hom] {P : Pair S} {U : Op S} {O : Set (Schemes.Point S)} {c : ApparentPeriods.Cycles P}
abbrev Sec (P : Pair S) (U : Op S) := Op.sections U (sheaf P)
abbrev chop {V : Op S} (h : V ≤ U) := Stalk.cut (sheaf P) (show V.val ≤ U.val from h)

def pair (c : ApparentPeriods.Cycles P) (a : Sec P U) (y : Schemes.Point S) := field a y (c y)

theorem pair_cut {V : Op S} (h : V ≤ U) (a : Sec P U) {y : Schemes.Point S} (hy : y ∈ Op.locus V) :
    pair c (chop h a) y = pair c a y := congrArg (fun v => v (c y)) (field_cut _ a hy)

theorem pair_near {V : Op S} (h : V ≤ U) (a : Sec P U) (hp : Probe p x) (hy : p x ∈ Op.locus V) :
    pair c (chop h a) ∘ p =ᶠ[𝓝 x] pair c a ∘ p :=
  (hp.continuous.eventually ((Op.open_locus V).eventually_mem hy)).mono fun _ hv => pair_cut h a hv

namespace Tile
variable (T : Tile P) (V : Region S) (h : V.U.val ≤ T.O)
open FreeConnection

theorem evaluates (a : T.Vec V.U.val) (y : Schemes.Point V.base) :
    pair c (T.write h a) (V.place y) = ((T.localLink V h).cycle y (c (V.place y))).eval (section_ a) := by
  change T.read a (V.place y) _ = _
  erw [T.read_eq,section_eval,T.row_eq]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (· * T.coord _ (c (V.place y)) i) ((at_op V.U (a i) (V.mem y)).trans (V.value y _))

def diff (δ : Derv V.U) (a : Sec P V.U) : Sec P V.U :=
  T.write h ((T.system V h).apply δ (T.coeff h a))

theorem coeff_diff (δ : Derv V.U) (a : Sec P V.U) :
    T.coeff h (T.diff V h δ a) = (T.system V h).apply δ (T.coeff h a) :=
  (T.coeff h).apply_symm_apply _
end Tile

end gEval

/-!
## Derivatives of pairings in free coordinates
-/

section gLaw

open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
open SharpLN.LN RationalEtale
variable {S : Schemes.Space} {n : ℕ} {p : Space n → Schemes.Point S} {x v : Space n}
variable [Smooth S.hom] {P : Pair S} {U : Op S} {O : Set (Schemes.Point S)} {c : ApparentPeriods.Cycles P}
namespace Tile
variable (T : Tile P) (V : Region S) (h : V.U.val ≤ T.O)
open FreeConnection

theorem law (ho : IsOpen O) (hc : ApparentPeriods.Flat P O c) (hp : Probe p x)
    (hx : p x ∈ O) (hy : p x ∈ Op.locus V.U) (δ : Derv V.U) (ht : Tangent V.U p x v δ)
    (a : Sec P V.U) : AnalyticAt ℂ (pair c a ∘ p) x ∧
      fderiv ℂ (pair c a ∘ p) x v = pair c (T.diff V h δ a) (p x) := by
  obtain ⟨q,ε,he,hq,hε,hv⟩ := V.lift_probe hp hy δ ht
  have e : V.place (q x) = p x := he.self_of_nhds
  have hz : q x ∈ V.place ⁻¹' O := by change V.place (q x) ∈ O; rw [e]; exact hx
  let w := fun y => (T.localLink V h).cycle y (c (V.place y))
  have hw := (T.localLink V h).flat O ho c hc
  let b := T.coeff h a
  have hb : T.write h b = a := (T.coeff h).symm_apply_apply _
  have hl : (fun z => (w (q z)).eval (section_ b)) =ᶠ[𝓝 x] pair c a ∘ p := by
    filter_upwards [he] with z he
    change V.place (q z) = p z at he
    exact (T.evaluates V h b (q z)).symm.trans (by rw [hb,he]; rfl)
  refine ⟨(hw.analytic q x hq hz (full V.ring) (at_full _) (section_ b)).congr hl,?_⟩
  have hr := hw.rule q x hq hz (full V.ring) (at_full _) _ ε hv (FreeConnection.lift (full V.ring) b)
  erw [ApparentFrames.lifts V.frame (T.system V h) δ _ ε hε] at hr
  rw [← hl.fderiv_eq,← e]
  exact hr.trans (T.evaluates V h _ (q x)).symm
end Tile

end gLaw

end
end SharpPeriods.GeometricGlue
