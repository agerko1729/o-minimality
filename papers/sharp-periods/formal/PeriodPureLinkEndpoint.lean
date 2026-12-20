module

public import PeriodPureLinkEndpoint.Balance

@[expose] public section

/-! # Compact classes annihilate precisely the endpoint part -/

noncomputable section
open Filter Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLinkEndpoint
open PureLink
open Cycles.Chains Cycles.Transport PureGerms PureDisk PureCup
open PureHigher (In EqIn)
open RelativeBetti (lattice)
variable {X Y:TopCat.{0}} {n:ℕ} {D:Set X} {x:X} {a b:X→ℂ}

variable {f g:Raw X 1}{u u':Rel D}{v v':Open D}

variable {f' g':Raw X 1} {t t':V X 2}
local notation "B" => PureCup.prod

open PureMeridian (IntVal)
open PureMarks (System)
variable {A:Atlas X} {M:Finset X}(S:System A M)

open PureMarks (W Space ReadsIn)

variable [T2Space X] [CompactSpace X]{v:Open (M:Set X)}{u:Rel (M:Set X)}

local notation "C" => curve S
local notation "m" => (M:Set X)
local notation "K" => DeligneRelativeCup.strip m 1

theorem zero_sum (p:R (delta a) u)(r:(C).cup u v=0):∑x:M,a x*S.periods v x=0:=by
  obtain ⟨g,k⟩:=open_rep v
  obtain ⟨b,h,e⟩:=adjust S a
  have i:Product (delta b) g ((C).cup u v):=(C).reads (change p e) h.vanish k
  rw [r] at i
  obtain ⟨z,j,w⟩:=i
  obtain ⟨f,rfl⟩:=(exact_iff _).mp j
  simpa only [show ∀x:M,b x=a x from fun x=>e _ x.prop] using balance S h k w

omit [CompactSpace X] in
theorem endpoint (a:X→ℂ):∃u:Rel m,R (delta a) u ∧ (K) u=0:=by
  have:=M.finite_toSet.to_subtype
  obtain ⟨u,t⟩:=DeligneRelativeCup.exists_class _ (coboundary a).closed (PurePairLattice.vanishes m (coboundary a).closed)
  exact ⟨u,t,PureCup.unique t.absolute (coboundary a)⟩

theorem kernel (v:Open m):(∀u:Rel m,(K) u=0→(C).cup u v=0) ↔ v∈(PureMarks.res M).range:=by
  constructor
  · intro k
    rw [←S.kernel]
    change S.periods v=0
    funext x
    obtain ⟨u,t,p⟩:=endpoint (M:=M) (fun z=>if z=x.val then 1 else 0)
    have z:=zero_sum S t (k u p)
    simpa only [Subtype.val_inj,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Pi.zero_apply] using z
  rintro ⟨w,rfl⟩ u k
  rw [show (C).cup u (PureMarks.res M w)=PureCup.cup X ((K) u) w from (C).absolute u w,k,map_zero,LinearMap.zero_apply]

end SharpPeriods.PureLinkEndpoint
end

noncomputable section
open Filter Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLinkEndpoint
open PureLink
open Cycles.Chains Cycles.Transport PureGerms PureDisk PureCup
open PureHigher (In EqIn)
open RelativeBetti (lattice)
variable {X Y:TopCat.{0}} {n:ℕ} {D:Set X} {x:X} {a b:X→ℂ}

variable {f g:Raw X 1}{u u':Rel D}{v v':Open D}

variable {f' g':Raw X 1} {t t':V X 2}
local notation "B" => PureCup.prod

open PureMeridian (IntVal)
open PureMarks (System)
variable {A:Atlas X} {M:Finset X}(S:System A M)

open PureMarks (W Space ReadsIn)

variable [T2Space X] [CompactSpace X]{v:Open (M:Set X)}{u:Rel (M:Set X)}

local notation "C" => curve S
local notation "m" => (M:Set X)
local notation "K" => DeligneRelativeCup.strip m 1

structure Claims :Prop where
  calculation :∀{X:TopCat.{0}}[T2Space X][CompactSpace X]{A:Atlas X}{M:Finset X}(S:System A M)
    (u:Rel (M:Set X))(v:Open (M:Set X))(a:X→ℂ),R (delta a) u→(curve S).cup u v=0→∑x:M,a x*S.periods v x=0
  annihilator :∀{X:TopCat.{0}}[T2Space X][CompactSpace X]{A:Atlas X}{M:Finset X}(S:System A M)
    (v:Open (M:Set X)),
    (∀u:Rel (M:Set X),DeligneRelativeCup.strip (M:Set X) 1 u=0→(curve S).cup u v=0) ↔ v∈(PureMarks.res M).range

theorem verified :Claims where
  calculation S _ _ _ p r:=zero_sum S p r
  annihilator S v:=kernel S v

end SharpPeriods.PureLinkEndpoint
