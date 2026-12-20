module

public import PeriodDeligneTate
public import PeriodDeligneEquations
public import PeriodDeligneEffective
public import PeriodPureOpen

@[expose] public section

/-! # Opposition under an extension by weight zero -/

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PureEndpoint
open Deligne DeligneGeometry RationalHodge
open PureOpen (one down)
variable {V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {N:Set U} (l:Hodge.Full L) (D:Mixed N) (q:V→ₗ[ℂ]U) (A:Submodule ℂ V)

structure Input :Prop where
  integral :MapsTo q L N
  surj :Surjective q
  zero :D.W 0=⊥
  shape :D.F=one (D.F 1)
  onto :A.map q=D.F 1
  faithful :Disjoint A q.ker

abbrev flags:=(Conjugation.lattice l).flags (one A) (down A)
def W (n:ℤ):Submodule ℂ V:=if n<0 then ⊥ else (D.W n).comap q

theorem up:Monotone (W D q):=by
  intro i j h;unfold W
  split_ifs <;> first | exact bot_le | exact Submodule.comap_mono (D.up h) | omega

include l in
theorem rational_comap (n:Hodge.Full N) (k:MapsTo q L N) {P:Submodule ℂ U}
    (r:Rational N P):Rational L (P.comap q):=by
  let f:=P.mkQ.comp q
  have j:MapsTo f L (fractions (P.mkQ '' N)):=fun x hx=>integral _ ⟨q x,k hx,rfl⟩
  have w:=DeligneEquations.rational l (quotient n P r).2 f j
  rwa [show f.ker=P.comap q by rw [LinearMap.ker_comp,P.ker_mkQ]] at w

variable {D q A}(m:Input (L:=L) D q A)
include m

theorem start:W D q 0=q.ker:=by rw [W,ite_eq_right (by omega),m.zero,Submodule.comap_bot]
theorem H (p:ℤ):(one A p).map q=D.F p:=by
  conv_rhs=>rw [m.shape]
  unfold one
  split_ifs
  · rw [Submodule.map_top,LinearMap.range_eq_top.mpr m.surj]
  · exact m.onto
  exact Submodule.map_bot _

theorem maps (s:Bool)(p:ℤ):((flags l A).flag s p).map q=D.flags.flag s p:=
  PureExact.map q l D.full (down A) D.down (PureExact.real q l D.full (fun _ p=>m.integral p)) (H m) s p

theorem disjoint (s:Bool){p:ℤ}(h:0<p):Disjoint ((flags l A).flag s p) q.ker:=by
  have d:Disjoint (one A p) q.ker:=m.faithful.mono_left ((down A) (show 1≤p by omega))
  cases s
  · exact d
  refine Submodule.disjoint_def.mpr fun x hx hy=>?_
  have e:conjugate l x=0:=Submodule.disjoint_def.mp d _ hx
    (DeligneTate.stable l (by rw [←start m,W,ite_eq_right (by omega)]
                              exact rational_comap l q D.full m.integral (D.rational _)) hy)
  exact (involution l).injective (e.trans (map_zero _).symm)

end SharpPeriods.PureEndpoint
end

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PureEndpoint
open Deligne DeligneGeometry RationalHodge
open PureOpen (one down)
variable {V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {N:Set U} (l:Hodge.Full L) (D:Mixed N) (q:V→ₗ[ℂ]U) (A:Submodule ℂ V)

variable {D q A} (m:Input (L:=L) D q A)
theorem initial (s:Bool) {p:ℤ} (hp:p≤0):(flags l A).flag s p=⊤:=by
  have v:one A p=⊤:=ite_eq_left hp
  cases s
  · exact v
  change (one A p).comap _=⊤
  rw [v,Submodule.comap_top]

include m
theorem neutral :Opposed (flags l A) (W D q) 0 where
  spans s p:=by
    by_cases k:p≤0
    · rw [initial l s k,top_inf_eq]
      exact le_sup_left.trans le_sup_left
    rw [initial l (!s) (show 0+1-p≤0 by omega),top_inf_eq]
    exact le_sup_right.trans le_sup_left
  disjoint s p x hx y hy d:=by
    rw [start m] at hx hy
    by_cases k:p≤0
    · have r:=Submodule.disjoint_def.mp (disjoint l m (!s) (show 0<0+1-p by omega)) y hy.1 hy.2
      rwa [r,add_zero] at d
    rw [Submodule.disjoint_def.mp (disjoint l m s (by omega)) x hx.1 hx.2]
    exact Submodule.zero_mem _

theorem positive {n:ℤ}(k:0<n):Opposed (flags l A) (W D q) n:=by
  have t:W D q n=(D.W n).comap q:=ite_eq_right (by omega)
  have u:W D q (n-1)=(D.W (n-1)).comap q:=ite_eq_right (by omega)
  have v (s p):((flags l A).flag s p ⊓ W D q n).map q=D.flags.flag s p ⊓ D.W n:=by
    rw [t,←maps l m];ext x
    constructor
    · rintro ⟨y,⟨a,b⟩,rfl⟩;exact ⟨⟨y,a,rfl⟩,b⟩
    rintro ⟨⟨y,a,rfl⟩,b⟩;exact ⟨y,⟨a,b⟩,rfl⟩
  constructor
  · intro s p x hx
    have h:q x∈D.W n:=t.le hx
    have i:=(D.opposed n).spans s p h
    rw [←v,←v,←Submodule.map_sup] at i
    obtain ⟨_,⟨y,hy,rfl⟩,d,hd,e⟩:=Submodule.mem_sup.mp i
    refine Submodule.mem_sup.mpr ⟨y,hy,x-y,?_,by abel⟩
    rw [u];change q (x-y)∈D.W (n-1)
    rw [map_sub,←e,add_sub_cancel_left];exact hd
  intro s p x hx y hy e
  rw [u] at e ⊢
  apply (D.opposed n).disjoint s p (q x) ((v _ _).le ⟨x,hx,rfl⟩) (q y) ((v _ _).le ⟨y,hy,rfl⟩)
  rw [←map_add];exact e

end SharpPeriods.PureEndpoint
