module

public import PeriodRationalTransport.Sheaf

@[expose] public section

/-!
# Comparing deck matrices along a common disc probe
-/

namespace SharpPeriods.RationalTransport

open Set Function Filter AlgebraicBundle AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## Transport of all analytic disc tests
-/

section tDisc

open scoped Classical Topology Schemes AlgebraicGeometry
variable {X : Schemes.Space} {M N : X.left.Modules}

variable {F : Connection M} {G : Connection N}

def Iso.disc (u : Iso F G) {r} {A : Exponential.Mat r} (D : DiscTransport F A) : DiscTransport G A where
  p := D.p
  b z := (D.b z).trans (u.equiv (D.p z))
  analytic := D.analytic
  periodic := D.periodic
  flat z hz v := by
    obtain ⟨O,ho,hx,g,hg,he⟩ := D.flat z hz v
    exact ⟨O,ho,hx,_,u.flat O ho g hg,he.mono fun y hy => congrArg (u.equiv (D.p y)) hy⟩
  shift z hz v := same (fun x => (u.equiv x).toLinearMap) (D.periodic z hz) (D.shift z hz v)

theorem Iso.quasi (u : Iso F G) (h : Quasi G) : Quasi F :=
  fun _ _ ⟨D⟩ => h _ _ ⟨u.disc D⟩

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]

theorem Iso.quasi_iff (u : Iso F G) : Quasi F ↔ Quasi G := ⟨u.symm.quasi,u.quasi⟩

theorem Iso.quasi_frames (u : Iso F G) (h : Quasi F) (hs : RegularSingular G) :
    Quasi G ∧ Rational G ∧ DefinableFrames G := by
  have hq := u.symm.quasi h
  exact ⟨hq,hs.rational G hq,hs.frames G hq⟩

end tDisc

/-!
## Quasi-unipotence descends to the image of an intertwiner
-/

section tPower

open scoped Matrix
open SharpLN.LN Matrix Exponential
variable {r k : ℕ} (u : Space r →ₗ[ℂ] Space k) {A : Mat r} {B : Mat k}

def Related (u : Space r →ₗ[ℂ] Space k) (A : Mat r) (B : Mat k) :=
  ∀ v, u (A *ᵥ v) = B *ᵥ u v

variable {u} (h : Related u A B)
include h
theorem Related.pow (i : ℕ) : Related u (A^i) (B^i) := by
  induction i with
  | zero => intro v; simp
  | succ i ih =>
    intro v
    rw [pow_succ,pow_succ,← mulVec_mulVec,← mulVec_mulVec,ih,h]

theorem Related.reduced : Related u (A - 1) (B - 1) := by
  intro v
  rw [sub_mulVec,sub_mulVec,one_mulVec,one_mulVec,map_sub,h]

theorem Related.quotient (hu : Surjective u) (hq : QuasiUnipotent A) : QuasiUnipotent B := by
  obtain ⟨i,hi,j,hj⟩ := hq
  refine ⟨i,hi,j,?_⟩
  ext a b
  obtain ⟨v,hv⟩ := hu (Pi.single b 1)
  have he := (h.pow i).reduced.pow j v
  rw [hj,zero_mulVec,map_zero,hv] at he
  simpa [mulVec,dotProduct,Pi.single_apply,mul_ite] using (congrFun he a).symm

theorem Related.sub (hu : Injective u) (hq : QuasiUnipotent B) : QuasiUnipotent A := by
  obtain ⟨i,hi,j,hj⟩ := hq
  refine ⟨i,hi,j,?_⟩
  ext a b
  have he := (h.pow i).reduced.pow j (Pi.single b 1)
  rw [hj,zero_mulVec,← map_zero u] at he
  simpa [mulVec,dotProduct,Pi.single_apply,mul_ite] using congrFun (hu he) a

end tPower

/-!
## Comparing deck matrices along a common disc probe
-/

section tCompare

open scoped Classical Topology Schemes AlgebraicGeometry
variable {X : Schemes.Space} {M N : X.left.Modules}

open Matrix SharpLN.LN
variable {F : Connection M} {G : Connection N} {r k : ℕ} {A : Exponential.Mat r} {B : Exponential.Mat k}

def arc (x : ℝ) := Complex.I + (x : ℂ)
theorem arc_pos (x) : 0 < (arc x).im := by simp [arc]
theorem arc_cont : Continuous arc := continuous_const.add Complex.continuous_ofReal
theorem arc_shift : arc 1 = arc 0 + 1 := by simp [arc]

theorem continuous_arc (D : DiscTransport F A) : Continuous (D.p ∘ arc) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hc : ContinuousAt (fun y : ℝ => fun _ : Fin 1 => arc y) x := continuousAt_pi.mpr fun _ => arc_cont.continuousAt
  have he := (D.analytic _ (arc_pos x)).continuous.comp (f := fun y : ℝ => fun _ : Fin 1 => arc y) hc
  exact he

theorem along_arc (D : DiscTransport F A) (v) : Along F (D.p ∘ arc) (fun y => D.b (arc y) v) := by
  intro x
  obtain ⟨O,ho,hx,g,hg,he⟩ := D.flat _ (arc_pos x) v
  exact ⟨O,ho,hx,g,hg,arc_cont.continuousAt.eventually he⟩

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
  {u : Family M N} (h : Preserves F G u)

include h in
theorem deck (D : DiscTransport F A) (E : DiscTransport G B) (he : D.p = E.p) :
    ∃ w : Space r →ₗ[ℂ] Space k, Related w A B ∧
      (Surjective (u (D.p (arc 0))) → Surjective w) ∧ (Injective (u (D.p (arc 0))) → Injective w) := by
  rcases D with ⟨p,a,ha,fa,pa,sa⟩
  rcases E with ⟨q,b,hb,fb,pb,sb⟩
  change p = q at he
  subst q
  let D : DiscTransport F A := ⟨p,a,ha,fa,pa,sa⟩
  let E : DiscTransport G B := ⟨p,b,hb,fb,pb,sb⟩
  let z := arc 0
  let w := ((b z).symm.toLinearMap.comp (u (p z))).comp (a z).toLinearMap
  refine ⟨w,fun v => ?_,fun hs => ((b z).symm.surjective.comp hs).comp (a z).surjective,
    fun hi => ((b z).symm.injective.comp hi).comp (a z).injective⟩
  have e (v : Space r) : u (p z) (a z v) = b z (w v) := ((b z).apply_symm_apply _).symm
  have ee := unique_along (p ∘ arc) _ (continuous_arc D) (h.along (along_arc D v)) (along_arc E (w v)) (t := 0) (e v)
  have ef : u (p (arc 1)) (a (arc 1) v) = b (arc 1) (w v) := congrFun ee 1
  rw [arc_shift] at ef
  apply (b z).injective
  rw [← e]
  have eg := same u (pa z (arc_pos 0)) (sa z (arc_pos 0) v)
  exact eq_of_heq (eg.symm.trans (ef.heq.trans (sb z (arc_pos 0) (w v))))

end tCompare

end
end SharpPeriods.RationalTransport
