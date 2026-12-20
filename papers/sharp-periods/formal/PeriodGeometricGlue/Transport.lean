module

public import PeriodGeometricGlue.Arithmetic

@[expose] public section

/-!
# Transport along all paths of the smooth base
-/

namespace SharpPeriods.GeometricGlue

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods ApparentPeriods

set_option autoImplicit false

noncomputable section

/-!
## Identification of cycle spaces with the fibers of the dual bundle
-/

section gDual

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

variable {P} {U V : S.left.Opens} {x : Schemes.Point S}
namespace Tile
variable (T : Tile P) (W : Region S) (i : W.U.val ≤ T.O) (hx : x ∈ Op.locus W.U)

def identify : P.cycles x ≃ₗ[ℂ] Dual (sheaf P) x :=
  (LinearEquiv.ofBijective (T.coord x) (T.bijective (i hx))).trans ((T.window W i).linear x hx).symm

theorem identity (c : P.cycles x) (j : Fin T.r) :
    (T.identify W i hx c).eval (T.frame i j) = T.coord x c j :=
  congrFun (((T.window W i).linear x hx).apply_symm_apply (T.coord x c)) j

theorem computes (c : P.cycles x) (a : Γ(sheaf P,U)) (hu : Schemes.origin x ∈ U) :
    (T.identify W i hx c).eval a = field a x c := by
  let w := T.identify W i hx c
  obtain ⟨Y,hy,e⟩ := Region.near (show Schemes.origin x ∈ W.U.val ⊓ U from ⟨hx,hu⟩)
  have k := e.trans inf_le_left
  have l := e.trans inf_le_right
  have m := k.trans i
  let b := Stalk.cut (sheaf P) l a
  have hg (j : Fin T.r) : w.eval (T.frame m j) = T.coord x c j := by
    have hr : Stalk.cut (sheaf P) k (T.frame i j) = T.frame m j := T.basis.res i k j
    rw [← hr,w.restrict k hy]
    exact T.identity W i hx c j
  have hd : w.eval b = field b x c := by
    rw [Dual.coordinates _ Y.U hy (T.basis.restrict m),(T.rep m b).eq hy]
    refine Finset.sum_congr rfl fun j _ => ?_
    change Op.value Y.U ((T.frame m).repr b j) x * w.eval (T.frame m j) = _
    erw [T.frame_repr,hg,at_op Y.U _ hy]
  exact (w.restrict l hy a).symm.trans (hd.trans (congrArg (fun v => v c) (field_cut l a hy)))
end Tile

variable (h : Local P)
include h in
theorem identification (x : Schemes.Point S) : ∃ e : P.cycles x ≃ₗ[ℂ] Dual (sheaf P) x,
    ∀ (U : S.left.Opens), Schemes.origin x ∈ U → ∀ a : Γ(sheaf P,U), ∀ c, (e c).eval a = field a x c := by
  obtain ⟨T,hT⟩ := Local.cover P h (Schemes.origin x)
  obtain ⟨V,hv,i⟩ := Region.near hT
  exact ⟨T.identify V i hv,fun _ hu a c => T.computes V i hv c a hu⟩

end gDual

/-!
## Transport along all paths of the smooth base
-/

section gLink

open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
open SharpLN.LN RationalEtale
variable {S : Schemes.Space} {n : ℕ} {p : Space n → Schemes.Point S} {x v : Space n}
variable [Smooth S.hom] {P : Pair S} {U : Op S} {O : Set (Schemes.Point S)} {c : ApparentPeriods.Cycles P}
variable (h : Local P)

def cycle (y : Schemes.Point S) := (identification h y).choose

theorem cycle_eval {y : Schemes.Point S} (hy : y ∈ Op.locus U) (a : Sec P U) :
    (cycle h y (c y)).eval a = pair c a y := (identification h y).choose_spec _ hy _ _

theorem cycle_near (hp : Probe p x) (hy : p x ∈ Op.locus U) (a : Sec P U) :
    (fun z => (cycle h (p z) (c (p z))).eval a) =ᶠ[𝓝 x] pair c a ∘ p :=
  (hp.continuous.eventually ((Op.open_locus U).eventually_mem hy)).mono fun _ hv => cycle_eval h hv a

theorem horizontal (ho : IsOpen O) (hc : ApparentPeriods.Flat P O c) :
    Horizontal (connection h) O (fun x => cycle h x (c x)) := by
  constructor
  · intro _ p x hp hx U hu a
    have ha := (correct h 0 a _ hu ho hx hc p x 0 rfl hp (Tangent.zero hu)).1
    exact ha.congr (cycle_near h hp hu a).symm
  intro _ p x hp hx U hu v δ ht a
  change fderiv ℂ (fun z => (cycle h (p z) (c (p z))).eval a) x v = (cycle h (p x) (c (p x))).eval (derive h δ a)
  rw [(cycle_near h (c := c) hp hu a).fderiv_eq,cycle_eval h hu]
  exact (correct h δ a _ hu ho hx hc p x v rfl hp ht).2

def link : Link P id (connection h) where
  cont := continuous_id
  cycle := cycle h
  flat _ ho _ hc := horizontal h ho hc

end gLink

end
end SharpPeriods.GeometricGlue
