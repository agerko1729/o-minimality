module

public import PeriodPureLinkIntegral.Subdivision

@[expose] public section

/-! # Integral relative cup product with the open complement -/

noncomputable section
open Filter Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLinkIntegral
open PureLink
open Cycles.Chains Cycles.Transport PureGerms PureDisk PureCup
open PureHigher (In EqIn)
open RelativeBetti (lattice)
variable {X Y:TopCat.{0}} {n:ℕ} {D:Set X} {x:X} {a b:X→ℂ}

variable {f g:Raw X 1}{u u':Rel D}{v v':Open D}

variable {f' g':Raw X 1} {t t':V X 2}
local notation "B" => PureCup.prod

open RationalHodge (ZC)
variable {T:Type}[TopologicalSpace T]

theorem lattice_of_local {r q:Raw X (n+1)}{w:V X (n+1)}
    (k:Reads r w)(h:Integral q)(e:∀x,At x r q):w∈lattice (P X) (n+1):=by
  intro z
  obtain ⟨c,t⟩:=integral_representative z
  let v:=RelativeBetti.IntegralChains.scalar c
  have l:Cycles.Chains.boundary X n v=0:=Cochains.empty_zero (boundary_relative ∅ n t)
  obtain ⟨U,j⟩:=cover e
  obtain ⟨i,hi⟩:=(U.small_chain v).exists
  have m:extend r (repeated X (n+1) i v)=extend q (repeated X (n+1) i v):=by
    refine supported_ext ?_ hi
    intro σ s;rw [extend_atom,extend_atom,j _ s]
  change w (RelativeBetti.inc (P X) (n+1) z)∈ZC
  rw [←k v _ t,←PureHigher.stable_all k.closed v l i,m]
  exact evaluate ((extend q).comp (repeated X (n+1) i))
    (repeated_integral (extend q) (fun σ=>by rw [extend_atom];exact h σ) i) c

theorem product (p:Integral f)(q:Integral g)(r:Product f g t):t∈lattice (P X) 2:=by
  obtain ⟨h,k,m⟩:=r
  apply lattice_of_local k _ m
  intro σ
  obtain ⟨a,ha⟩:=p (face σ 2)
  obtain ⟨b,hb⟩:=q (face σ 0)
  exact ⟨a*b,by rw [PureCup.prod_eq,Int.cast_mul,ha,hb]⟩

theorem open_integral (h:v∈lattice (P (Part Dᶜ)) 1):∃g,O g v∧Integral g:=by
  obtain ⟨q,k,t⟩:=exists_integral h
  refine ⟨up q,by rw [O,raw_up];exact k,fun σ=>?_⟩
  unfold up
  split
  · exact t _
  exact ⟨0,Int.cast_zero⟩

end SharpPeriods.PureLinkIntegral
end

noncomputable section
open Filter Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLinkIntegral
open PureLink
open Cycles.Chains Cycles.Transport PureGerms PureDisk PureCup
open PureHigher (In EqIn)
open RelativeBetti (lattice)
variable {X Y:TopCat.{0}} {n:ℕ} {D:Set X} {x:X} {a b:X→ℂ}

variable {f g:Raw X 1}{u u':Rel D}{v v':Open D}

variable {f' g':Raw X 1} {t t':V X 2}
local notation "B" => PureCup.prod

open PureMarks (System Space)
variable {A:Atlas X}{M:Finset X}(S:System A M)[T1Space X]
theorem pairs {a:Rel (M:Set X)}{b:Open (M:Set X)}(h:a∈lattice (pair (M:Set X)) 1)
    (k:b∈lattice (P (Space M)) 1):(curve S).cup a b∈lattice (P X) 2:=by
  obtain ⟨f,j,l⟩:=PurePairLattice.exists_integral _ h
  obtain ⟨q,t,v,d⟩:=prepared S j
  obtain ⟨g,u,r⟩:=open_integral k
  exact product (d l) r ((curve S).reads t v u)

structure Claims :Prop where
  ordinary :∀{X:TopCat.{0}}{n:ℕ}{r q:Raw X (n+1)}{w:V X (n+1)},
    Reads r w→Integral q→(∀x,At x r q)→w∈lattice (P X) (n+1)
  paired :∀{X:TopCat.{0}}[T1Space X]{A:Atlas X}{M:Finset X}(S:System A M)
    (u:Rel (M:Set X))(v:Open (M:Set X)),u∈lattice (pair (M:Set X)) 1→v∈lattice (P (Space M)) 1→
      (curve S).cup u v∈lattice (P X) 2

theorem verified :Claims where
  ordinary k h e:=lattice_of_local k h e
  paired S _ _:=pairs S

end SharpPeriods.PureLinkIntegral
