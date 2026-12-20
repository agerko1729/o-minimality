module

public import PeriodPureEndpoint.Extension

@[expose] public section

/-! # Mixed structures with a graded piece of type (0,0) -/

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PureEndpoint
open Deligne DeligneGeometry RationalHodge
open PureOpen (one down)
variable {V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {N:Set U} (l:Hodge.Full L) (D:Mixed N) (q:V→ₗ[ℂ]U) (A:Submodule ℂ V)

variable {D q A}(m:Input (L:=L) D q A)

def mixed:Mixed L where
  full:=l
  W:=W D q
  F:=one A
  up:=up D q
  down:=down A
  bounds:=by
    obtain ⟨n,hn⟩:=D.bounds.2
    refine ⟨⟨-1,rfl⟩,max n 0,?_⟩
    rw [W,ite_eq_right (by omega),top_unique (hn.ge.trans (D.up (le_max_left _ _))),Submodule.comap_top]
  ends:=⟨⟨0,rfl⟩,⟨2,rfl⟩⟩
  rational i:=by
    unfold W;split
    · exact DeligneTate.rational_bot
    exact rational_comap l q D.full m.integral (D.rational _)
  opposed i:=by
    rcases lt_trichotomy i 0 with h|rfl|h
    · apply DeligneGeometry.empty
      rw [W,W,ite_eq_left h,ite_eq_left (by omega)]
    · exact neutral l m
    exact positive l m h

theorem projection:(mixed l m).Maps D q where
  rational _ b:=integral _ (m.integral b)
  weight n:=by change W D q n≤_;unfold W;split;exact bot_le;exact le_rfl
  hodge p:=Submodule.map_le_iff_le_comap.mp (H m p).le

theorem ready:DeligneEffective.Effective (mixed l m):=⟨rfl,rfl⟩

structure Claims : Prop where
  extension :∀{V U:Type}[AddCommGroup V][Module ℂ V][AddCommGroup U][Module ℂ U]
    {L:Set V} {N:Set U} (l:Hodge.Full L)(D:Mixed N)(q:V→ₗ[ℂ]U)(A:Submodule ℂ V)
    (m:Input (L:=L) D q A),DeligneEffective.Effective (mixed l m) ∧ (mixed l m).Maps D q ∧
    (mixed l m).W 0=q.ker ∧ (mixed l m).F 1=A

theorem verified :Claims where
  extension l _ _ _ m:=⟨ready l m,projection l m,start m,rfl⟩

end SharpPeriods.PureEndpoint
