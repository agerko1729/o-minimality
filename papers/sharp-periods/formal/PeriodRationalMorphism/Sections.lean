module

public import PeriodRationalMorphism.Definable
public import PeriodRationalMorphism.Gluing

@[expose] public section

/-!
# Compatibility with the connections in all directions
-/

namespace SharpPeriods.RationalMorphism

open Set Function Filter AlgebraicBundle RationalEtale RationalTransport

set_option autoImplicit false

noncomputable section

/-!
## Realizing the transpose on local sections
-/

section mSections

open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
variable (P : Patch M N) (e : Family M N)
  {F : Connection M} {G : Connection N}
open CategoryTheory AlgebraicGeometry

theorem lifts {v : Index P → P.C.ring} (h : RationalSections.Recovers (entry P e) v) :
    Lifts e P.C.U.val := by
  let T (i : Fin P.D.r) := ∑ j, v (i,j) • P.C.frame j
  have he (i : Fin P.D.r) : Represents e (P.D.frame i) (T i) := by
    intro y hy a
    obtain ⟨x,rfl⟩ : ∃ x, Op.point P.C.U x = y := ⟨_,Op.point_char _ hy⟩
    have hr := congrFun (output P e x a) i
    change (∑ j,entry P e (i,j) x * a.eval (P.C.frame j)) = (e _ a).eval (P.D.frame i) at hr
    change a.eval (∑ j, v (i,j) • P.C.frame j) = _
    rw [a.linear P.C.U hy]
    simp only [value]
    exact (Finset.sum_congr rfl (fun j _ => congrArg (· * _) (h (i,j) x).symm)).trans hr
  intro u
  let c : Fin P.D.r → P.C.ring := P.D.frame.repr u
  refine ⟨∑ i, c i • T i,fun y hy a => ?_⟩
  rw [a.linear P.C.U hy,(e y a).coordinates P.C.U hy P.basis]
  exact Finset.sum_congr rfl (fun i _ => congrArg (_ * ·) (he i y hy a))

variable [AlgebraicGeometry.Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
variable [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
theorem on_scheme (h : Preserves F G e) (hf : DefinableFrames F) (hg : DefinableFrames G) :
    Algebraic e := by
  intro U x hx
  obtain ⟨P,hx',hi⟩ := patch (M := M) (N := N) U x hx
  obtain ⟨v,⟨hv,_⟩,_⟩ := algebraic P e h (hf _) (hg _)
  exact ⟨P.C.U.val,hx',hi,lifts P e hv⟩

end mSections

/-!
## Compatibility with the connections in all directions
-/

section mCommutes

open CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
variable {U : X.left.Opens}
variable {F : Connection M} {G : Connection N} {e : Family M N}

def Flat (F : Connection M) (G : Connection N) (f : N ⟶ M) :=
  ∀ (U : Op X) (d : Derivation ℂ (Op.ring U) (Op.ring U)) (a : Op.sections U N),
    (F.affine U).apply d (f.app U.val a) = f.app U.val ((G.affine U).apply d a)

theorem axis (C : Chart M) (h : Preserves F G e) {v : Op.sections C.U N} {w : C.sections}
    (hw : Represents e v w) (i : Fin C.n) :
    Represents e ((G.affine C.U).apply (C.d i) v) ((F.affine C.U).apply (C.d i) w) := by
  intro x hx a
  obtain ⟨B,hB,_⟩ := C.solutions F x hx univ_mem
  let u := B.family ((B.basis x hB).symm a)
  have hu : u x = a := (B.eqn _ hB _).symm.trans ((B.basis x hB).apply_symm_apply _)
  have hg := h B.O B.opened u (B.flat _)
  obtain ⟨s,D,_,_,_,hp,_,_,_⟩ := C.near x hx univ univ_mem
  have hD := Etale.zone_zero D
  let p := C.path s D
  change p 0 = x at hp
  have hm : p 0 ∈ B.O := hp.symm ▸ hB
  have he : (fun z => (u (p z)).eval w) = (fun z => (e (p z) (u (p z))).eval v) :=
    funext fun z => hw _ (C.mem s _) _
  have ha := (show AlgebraicBundle.Horizontal F B.O u from B.flat _).rule p 0 (C.probe s D hD) hm
    C.U (C.mem s _) _ _ (C.tangent s D hD i) w
  have hb := hg.rule p 0 (C.probe s D hD) hm C.U (C.mem s _) _ _ (C.tangent s D hD i) v
  rw [he,hp,hu] at ha
  rw [hp,hu] at hb
  exact ha.symm.trans hb

theorem directions (C : Chart M) (h : Preserves F G e) {v : Op.sections C.U N} {w : C.sections}
    (hw : Represents e v w) (d : Derivation ℂ C.ring C.ring) :
    Represents e ((G.affine C.U).apply d v) ((F.affine C.U).apply d w) := by
  intro x hx a
  rw [Fields.expand C.coordinates d]
  simp only [map_sum,map_smul,AddMonoidHom.finsetSum_apply,AddMonoidHom.smul_apply]
  rw [a.linear _ hx,(e x a).linear _ hx]
  exact Finset.sum_congr rfl (fun i _ => congrArg (_ * ·) (axis C h hw i x hx a))

variable [AlgebraicGeometry.Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
theorem differential (h : Preserves F G e) {U : Op X} {v : Op.sections U N} {w : Op.sections U M}
    (hw : Represents e v w) (d : Derivation ℂ (Op.ring U) (Op.ring U)) :
    Represents e ((G.affine U).apply d v) ((F.affine U).apply d w) := by
  intro x hx a
  obtain ⟨C,hc,hi⟩ := shrink M U.val (Schemes.origin x) hx
  let h' : C.U ≤ U := hi
  have hr := directions C h (hw.restrict hi) (Op.prolong U C.U h' d) x hc a
  rw [← F.res h' (Op.related U C.U h' d),← G.res h' (Op.related U C.U h' d),a.restrict hi hc,(e x a).restrict hi hc] at hr
  exact hr

theorem Realizes.flat {f : N ⟶ M} (hf : Realizes e f) (h : Preserves F G e) : Flat F G f :=
  fun U d a => (differential h (hf U.val a) d).unique (hf U.val _)

end mCommutes

end
end SharpPeriods.RationalMorphism
