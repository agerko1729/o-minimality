module

public import PeriodPureMeridian.Integral

@[expose] public section

/-! # The normalized logarithmic differential generates integral cohomology -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureMeridian
open PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}

namespace Disk
variable (D:Disk X)

theorem turns {b:Bool}{x:X}(h:x∈(D.side b).target):
    IntVal (unitPeriod⁻¹*(D.branch b x-log (D.v x)-log (dir b))):=by
  have n:=slitPlane_ne_zero (show dir b*D.v x∈slitPlane from h.2)
  have t:exp (D.branch b x)=exp (log (D.v x)+log (dir b)):=by
    rw [branch,exp_log n,exp_add,exp_log (right_ne_zero_of_mul n),exp_log (left_ne_zero_of_mul n),mul_comm]
  obtain ⟨k,hk⟩:=exp_eq_exp_iff_exists_int.mp t
  have k':D.branch b x-log (D.v x)-log (dir b)=unitPeriod*(k:ℂ):=by
    simp only [unitPeriod];linear_combination hk
  exact ⟨k,by rw [k',inv_mul_cancel_left₀ unitPeriod_ne_zero]⟩

theorem normalized {u:V (Part D.U) 1}(h:Reads (raw D.U D.differential) u):
    unitPeriod⁻¹ • u∈RelativeBetti.lattice (P (Part D.U)) 1:=by
  let p:=fun x:X=>log (D.v x)
  let f:=unitPeriod⁻¹ • (raw D.U D.differential - delta (p ∘ i D.U))
  have k:Reads f (unitPeriod⁻¹ • u):=by
    simpa only [sub_zero] using (h.sub (coboundary _)).smul unitPeriod⁻¹
  refine (lattice_iff _).mpr ⟨_,k,integral_of_local k.closed fun y=>?_⟩
  let b:=D.choose y
  have a:((i D.U) ⁻¹' (D.side b).target)∈𝓝 y:=
    (i _).continuous.continuousAt.preimage_mem_nhds ((D.side b).open_target.mem_nhds (D.chosen y.prop))
  refine ⟨_,a,fun σ t=>?_⟩
  let τ:=(i D.U).comp σ
  have l (j):IntVal (unitPeriod⁻¹*(D.branch b (atV τ j)-p (atV τ j)-log (dir b))):=D.turns (t (.single j))
  have e:= (l 1).sub (l 0)
  change IntVal (unitPeriod⁻¹*(D.differential τ-delta p τ))
  rw [D.onSide b τ t]
  convert e using 1
  unfold delta
  ring

theorem integers (u:V (Part D.U) 1):u∈RelativeBetti.lattice (P (Part D.U)) 1 ↔IntVal (D.period Subset.rfl u):=by
  refine ⟨D.integral _,fun ⟨m,h⟩=>?_⟩
  obtain ⟨x,v⟩:=exists_class (closed_iff.mp D.closed)
  have t:=D.normalized v
  have e:u=(m:ℂ) • unitPeriod⁻¹ • x:=by
    apply D.bijective.1
    rw [map_smul,map_smul,D.apply _ v,computes,smul_eq_mul,smul_eq_mul,inv_mul_cancel₀ unitPeriod_ne_zero,mul_one,h]
  rw [e]
  intro y
  obtain ⟨n,hn⟩:=t y
  refine ⟨m*n,?_⟩
  change (↑(m*n):ℂ)=(m:ℂ)*_
  rw [Int.cast_mul,hn]

end Disk
end SharpPeriods.PureMeridian
