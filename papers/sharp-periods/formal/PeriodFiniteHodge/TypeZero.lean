module

public import PeriodFiniteHodge.Lattice

@[expose] public section

/-!
# A pure rational Hodge structure of type (0,0) from a positive integral form
-/

noncomputable section

open Set Function Module
open scoped Classical ComplexOrder

namespace SharpPeriods.FiniteHodge

open Hodge RationalHodge
variable {V T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup T] [Module ℂ T]
  {L : Set V} {M : Set T}

variable {h : Full L} {B : Bil V}

def cc : Anti ℂ ℂ := { toFun := star, map_add' := star_add, map_smul' := star_mul' }

theorem Positive.real (p : Positive h B) (a b : V) :
    star (B a b) = B (conjugate h a) (conjugate h b) := by
  have e (x : V) (hx : x ∈ L) : cc.comp (B x) = (B x).comp (conjugate h) := by
    refine determines h fun y hy => ?_
    obtain ⟨c,hc⟩ := p.integral x hx y hy
    change (c : ℂ) = B x y at hc
    change star (B x y) = B x (conjugate h y)
    rw [conjugate_mem h y hy,← hc,star_intCast]
  have g : cc.comp (B.flip b) = (B.flip (conjugate h b)).comp (conjugate h) := by
    refine determines h fun x hx => ?_
    change star (B x b) = B (conjugate h x) (conjugate h b)
    rw [conjugate_mem h x hx]
    exact DFunLike.congr_fun (e x hx) b
  exact DFunLike.congr_fun g a

theorem Positive.rational (p : Positive h B) (a : V) (ha : a ∈ fractions L)
    (b : V) (hb : b ∈ fractions L) : ∃ c : ℚ, B a b = (c : ℂ) := by
  obtain ⟨m,hm,ha⟩ := ha
  obtain ⟨n,hn,hb⟩ := hb
  obtain ⟨c,hc⟩ := p.integral _ ha _ hb
  change (c : ℂ) = B (m • a) (n • b) at hc
  rw [← Nat.cast_smul_eq_nsmul ℂ,← Nat.cast_smul_eq_nsmul ℂ,map_smul B,LinearMap.smul_apply,map_smul] at hc
  refine ⟨(c : ℚ) / (m * n),?_⟩
  push_cast
  apply (eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hn.ne'))).mpr
  rw [hc]
  simp only [smul_eq_mul]
  ring

def pure (p : Positive h B) : Hodge.Decomposition.HodgeStructure V 0 where
  conjugate := conjugate h
  invol := involution h
  B := B
  real := p.real
  symmetric := by simpa only [pow_zero,one_mul] using p.symmetric
  H _ := ⊤
  spans := iSup_const
  conjugation _ _ _ := Submodule.mem_top
  pairs i j e := (e (Fin.ext (by omega))).elim
  positive i x _ hx := by
    have e : i.val = 0 := by omega
    simpa only [e,Nat.cast_zero,mul_zero,sub_zero,zpow_zero,one_mul] using p.positive x hx

end SharpPeriods.FiniteHodge
