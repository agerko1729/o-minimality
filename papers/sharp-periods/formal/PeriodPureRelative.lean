module

public import PeriodPureRelative.Cup

@[expose] public section

/-! # Weights zero through two for marked open curves -/

noncomputable section
open CategoryTheory Function Set Filter
open scoped Classical Topology
namespace SharpPeriods.PureRelative
open PureMarks PureLogarithm PureCup PureDisk PureGerms DeligneGeometry DeligneRelativeCup
open Cycles.Transport (pair)
open RelativeBetti (lattice)
variable {X Y:TopCat.{0}} {A:Atlas X} {M:Finset X} (N:Set Y) (e:Y≃ₜSpace M)

open RelativeBetti (HZ)
open PureRiemann (full)
variable [T2Space X] [CompactSpace X] [Module.Finite ℤ (HZ (P X) 1)] [Module.Finite ℤ (HZ (P (Space M)) 1)]
    {S:System A M}(r:PureOpen.Result S)

open PureDegeneration PureRiemann DeligneGradedPolarization
variable [DiscreteTopology N](l:Hodge.Full (L N))
local notation "K" => structureOne N e r l
local notation "q" => projection N e
local notation "R" => LinearMap.range (res M)

structure Result:Prop where
  weights:∀n,(K).W n=if n<0 then ⊥ else if n=0 then (strip N 1).ker
    else if n=1 then (R).comap q else ⊤
  hodge:(K).F=PureOpen.one (flag A N e)
  ready:DeligneEffective.Effective K
  projected:(K).Maps (base r) q
  strict:∀j,((K).F j).map q=(base r).F j
  forms:Module.finrank ℂ (flag A N e)=PureOpen.genus A+(M.card-1)
  endpoints:∀x∈(K).W 0,∃(g:Y→ℂ)(c:DeligneEndpoints.Constant N g),DeligneEndpoints.class_ N g c=x
  polarizable:All K
  compact:∃z:Z2 X,Oriented (periods A) z∧
    ∃B:Polarized ((K).gr_full 1) 1 ((K).grF 1),
    ∀x y:(K).W 1,∀v w,(q) x.val=res M v→(q) y.val=res M w→
      B.H.B ((K).pr 1 x) ((K).pr 1 y)=PureRiemann.pair z v w
  punctures:∃B:Polarized ((K).gr_full 2) 2 ((K).grF 2),
    ∀x y:(K).W 2,B.H.B ((K).pr 2 x) ((K).pr 2 y)=∑i,S.periods ((q) x.val) i*S.periods ((q) y.val) i

theorem result:Result N e r l:=by
  refine ⟨weights N e r l,hodge N e r l,effective N e r l,projects N e r l,PureEndpoint.H (input N e r),dimension N e r,?_,
    polarized N e r l,compact N e r l,punctures N e r l⟩
  rw [zeroGrade,kernel]
  exact fun x hx=>DeligneEndpoints.representative N ⟨x,hx⟩

structure Claims :Prop where
  graded:∀{X Y:TopCat.{0}} {A:Atlas X} {M:Finset X} (N:Set Y) (e:Y≃ₜSpace M)
    [T2Space X] [CompactSpace X] [Module.Finite ℤ (HZ (P X) 1)] [Module.Finite ℤ (HZ (P (Space M)) 1)]
    {S:System A M}(r:PureOpen.Result S)[DiscreteTopology N](l:Hodge.Full (L N)),Result N e r l

theorem verified:Claims:=⟨@result⟩

end SharpPeriods.PureRelative
