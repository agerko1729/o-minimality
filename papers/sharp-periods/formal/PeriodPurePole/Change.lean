module

public import PeriodPurePole.Coordinates

@[expose] public section

/-! # Changing logarithmic primitives under a conformal coordinate change -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PurePole
open PureLogarithm PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {A:Atlas X}
variable {M:Finset X}

variable {B:Atlas X}(h:PureLogarithm.Compatible A B) (k:PureLogarithm.Compatible B A)

include h k in
theorem adjust (x:X):∃p,Regular A x p ∧ ∀ᶠy in 𝓝 x,y≠x→Same y (branch B x y) (p+branch A x y):=by
  obtain ⟨u,hu,v⟩:=(order_one h k x).derivative
  obtain ⟨p,j,w⟩:=primitives hu
  obtain ⟨t,_⟩:=small A x univ_mem
  obtain ⟨s,_⟩:=small B x univ_mem
  have l:=((A.chart x).symm.continuousAt (A.center x)).eventually (eventually_mem_nhds_iff.mpr (v.and w))
  refine ⟨p,j,?_⟩
  filter_upwards [l,t.c.open_target.mem_nhds t.mem,s.c.open_target.mem_nhds s.mem,
    (A.chart x).open_target.mem_nhds (A.center x),(B.chart x).open_target.mem_nhds (B.center x)] with y r ht hs a b m
  have at':y∈t.toDisk.U:=by rw [t.set_U];exact ⟨ht,m⟩
  have bs:y∈s.toDisk.U:=by rw [s.set_U];exact ⟨hs,m⟩
  have n:(A.chart x).symm y≠center A x:=by
    intro e;exact m (((A.chart x).right_inv a).symm.trans ((congrArg (A.chart x) e).trans (pivot _ _)))
  apply PurePositive.local_constant (f:=branch B x y-(p+branch A x y)) a
  filter_upwards [r,branch_derivative t at',log_across h s bs a b,eventually_ne_nhds n] with z e i d u
  have q:=d.sub (e.2.add i)
  have f:HasDerivAt ((branch B x y-(p+branch A x y)) ∘ A.chart x) 0 z:=by
    have z':= (e.1 u).2
    simp only [Nat.cast_one,one_div,comp_apply] at z'
    rw [z',sub_self] at q
    exact q
  exact ⟨f.differentiableAt,f.deriv⟩

include h k in
theorem primitive {a:X→ℂ}{v:ℂ}(w:x∈W M→v=0)
    (l:∀ᶠy in 𝓝 x,y∈W M→Near f y (a+v • branch B x y)):
    ∃b,Regular A x b ∧ ∀ᶠy in 𝓝 x,y∈W M→Near f y ((a+b)+v • branch A x y):=by
  obtain ⟨p,t,r⟩:=adjust h k x
  refine ⟨v • p,analyticAt_const.mul t,?_⟩
  filter_upwards [l,r] with y j q s
  by_cases e:y=x
  · have d:=w (e ▸ s)
    simpa [d] using j s
  refine (j s).change ?_
  filter_upwards [q e] with z b
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at b ⊢
  linear_combination v*b

include h k in
theorem convertLocal {v:ℂ}(w:x∈W M→v=0)(l:PureLogarithm.Local B M f x v):PureLogarithm.Local A M f x v:=by
  obtain ⟨a,t,j⟩:=l
  obtain ⟨b,m,p⟩:=primitive h k w j
  exact ⟨a+b,(t.compatible h).add m,p⟩

include h k in
theorem weaken (l:Log B M f):Log A M f:=fun x=>by
  obtain ⟨v,w,t⟩:=l x
  exact ⟨v,w,convertLocal h k w t⟩

include h k in
theorem canonical (M:Finset X):flag A M=flag B M:=by
  apply le_antisymm
  · rintro _ ⟨f,u,v⟩;exact ⟨f,u,weaken k h v⟩
  rintro _ ⟨f,u,v⟩;exact ⟨f,u,weaken h k v⟩

end SharpPeriods.PurePole
