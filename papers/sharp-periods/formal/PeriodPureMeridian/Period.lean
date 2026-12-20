module

public import PeriodPureMeridian.Log

@[expose] public section

/-! # The meridian period of a logarithmic primitive -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureMeridian
open PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}

namespace Disk
variable (D:Disk X)

theorem difference (b):D.branch b (D.anchor true)-D.branch b (D.anchor false)=dir b*(Real.pi:ℂ)*I:=by
  have e (j):D.v (D.anchor j)=(D.r/2:ℝ)*(dir j*I):=by
    rw [v,anchor,D.c.left_inv (D.spike j).1,ordinate,point,add_sub_cancel_left]
  rw [branch,branch,e,e]
  have p:=log_ofReal_mul (half_pos D.pos) I_ne_zero
  have q:=log_ofReal_mul (half_pos D.pos) (neg_ne_zero.mpr I_ne_zero)
  rw [mul_neg] at q
  cases b <;> simp only [dir,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,mul_neg,neg_neg,
    p,q,log_I,log_neg_I] <;>ring

theorem computes :D.read D.differential=unitPeriod:=by
  change D.differential (D.edge true)-D.differential (D.edge false)=_
  rw [evaluate _ (D.onSide _),evaluate _ (D.onSide _),difference,difference]
  simp only [dir,Bool.false_eq_true,↓reduceIte,unitPeriod];ring

abbrev coeff (f:Raw X 1):= D.read f/unitPeriod

theorem decompose (h:ClosedIn D.U f):∃a:X→ℂ,Pulls (f-D.coeff f • D.differential) a D.U:=by
  have s:ClosedIn D.U (f-D.coeff f • D.differential):=by
    intro σ k
    rw [PureDisk.difference,h σ k]
    have e:=D.closed σ k
    rw [three] at e
    rw [three]
    simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination -D.coeff f*e
  apply (D.classification s).mp
  rw [map_sub,map_smul,computes,smul_eq_mul,coeff,div_mul_cancel₀ _ unitPeriod_ne_zero,sub_self]

theorem near (h:ClosedIn D.U f):∃a:X→ℂ,∀x∈D.U,Near f x (a+D.coeff f • D.germ x):=by
  obtain ⟨a,l⟩:=D.decompose h
  refine ⟨a,fun x k=>?_⟩
  have t:Near (f-D.coeff f • D.differential) x a:=⟨_,D.opens.mem_nhds k,l⟩
  simpa only [sub_add_cancel] using t.add ((D.close k).smul (D.coeff f))

theorem detect (h:ClosedIn D.U f) {c:ℂ} {a:X→ℂ}(l:∀x∈D.U,Near f x (a+c • D.germ x)):
    D.read f=c*unitPeriod:=by
  have t (b):Pulls f (a+c • D.branch b) (D.side b).target:=by
    apply pulls (h.mono (D.mem b))
    intro y hy
    have k:=D.mem b hy
    apply (l y k).change
    filter_upwards [D.equalBranch (D.chosen k) hy] with z hz
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,germ]
    linear_combination c*hz
  change f (D.edge true)-f (D.edge false)=_
  rw [evaluate _ (t true),evaluate _ (t false)]
  have p:=D.difference true
  have q:=D.difference false
  simp only [dir,Bool.false_eq_true,↓reduceIte] at p q
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,unitPeriod]
  linear_combination c*p-c*q

end Disk
end SharpPeriods.PureMeridian
