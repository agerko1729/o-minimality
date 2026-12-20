module

public import PeriodPureRelative.Maps

@[expose] public section

/-! # Integral cup and meridian polarizations on the relative grades -/

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PureRelative
open Deligne DeligneGeometry RationalHodge
open PureOpen (one down)
variable {V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {N:Set U} (l:Hodge.Full L) (D:Mixed N) (q:V→ₗ[ℂ]U) (A:Submodule ℂ V)

open PureDegeneration
variable (K:Mixed L) {k:ℕ} (t:K.W k→ₗ[ℂ]U)
    {u:Hodge.Full N}{G:ℤ→Submodule ℂ U}(P:Polarized u k G)

theorem grade (e:∀x:K.W k,t x=0↔x.val∈K.prev k)
    (r:∀x:K.W k,x.val∈L → t x∈N)(s:∀(x:K.W k) p,x.val∈K.F p→t x∈G p):
    ∃B:Polarized (K.gr_full k) k (K.grF k),∀x y:K.W k,B.H.B (K.pr k x) (K.pr k y)=P.H.B (t x) (t y):=by
  let f:K.gr k→ₗ[ℂ]U:=(low _ _).liftQ t (fun x h=>(e x).mpr h)
  have j:Injective f:=LinearMap.ker_eq_bot.mp (bot_unique (by
    intro x hx
    obtain ⟨v,rfl⟩:=(low _ _).mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((e v).mp hx)))
  have w:MapsTo f (K.grL k) N:=by rintro _ ⟨x,h,rfl⟩;exact r x h
  have a:DelignePolarizedSub.Embeds P f (K.gr_full k) (K.grF k):=
    ⟨(K.pure k).opposed false,j,fun _ h=>RationalHodge.integral _ (w h),by
      rintro p _ ⟨x,h,rfl⟩;exact s x p h⟩
  let b:=a.conclude 1 (by omega) (by
    intro x hx y hy
    rw [one_nsmul]
    exact P.integral _ (w hx) _ (w hy))
  refine ⟨b,fun x y=>?_⟩
  change (↑(1:ℕ):ℂ)*P.H.B (t x) (t y)=_
  rw [Nat.cast_one,one_mul]

end SharpPeriods.PureRelative
end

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

theorem zeroGrade:(K).W 0=(q).ker:=PureEndpoint.start (input N e r)
theorem oneGrade:(K).W 1=(R).comap q:=rfl
theorem twoGrade:(K).W 2=⊤:=weights N e r l 2
theorem projects:(K).Maps (base r) q:=PureEndpoint.projection ..

def compactMap:(K).W 1→ₗ[ℂ]R:=
  ((q).domRestrict ((K).W 1)).codRestrict R (fun x=>(oneGrade N e r l).le x.prop)

theorem compact:
    ∃z:Z2 X,Oriented (PureDisk.periods A) z∧
    ∃B:Polarized ((K).gr_full 1) 1 ((K).grF 1),
    ∀x y:(K).W 1,∀v w,(q) x.val=res M v→(q) y.val=res M w→
      B.H.B ((K).pr 1 x) ((K).pr 1 y)=PureRiemann.pair z v w:=by
  obtain ⟨z,h,P,k⟩:=r.first
  let t:=compactMap N e r l
  have m (x:(K).W 1):t x=0↔x.val∈(K).prev 1:=by
    change t x=0↔x.val∈(K).W 0
    rw [zeroGrade];exact ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩
  obtain ⟨B,a⟩:=grade K t P m (fun _ j=>integral N e j)
    (fun _ p j=>(projects N e r l).hodge p j)
  refine ⟨z,h,B,fun x y v w i j=>?_⟩
  refine (a x y).trans ?_
  rw [show t x=(res M).rangeRestrict v from Subtype.ext i,
    show t y=(res M).rangeRestrict w from Subtype.ext j,k]

theorem punctures:
    ∃B:Polarized ((K).gr_full 2) 2 ((K).grF 2),
    ∀x y:(K).W 2,B.H.B ((K).pr 2 x) ((K).pr 2 y)=∑i,S.periods ((q) x.val) i*S.periods ((q) y.val) i:=by
  obtain ⟨P,k⟩:=r.last
  let t:=(R).mkQ.comp ((q).domRestrict ((K).W 2))
  have m (x:(K).W 2):t x=0↔x.val∈(K).prev 2:=by
    change t x=0↔x.val∈(K).W 1
    rw [oneGrade];exact Submodule.Quotient.mk_eq_zero _
  obtain ⟨B,a⟩:=grade K t P m (fun _ j=>⟨_,integral N e j,rfl⟩)
    (fun _ p j=>⟨_,(projects N e r l).hodge p j,rfl⟩)
  exact ⟨B,fun x y=>(a x y).trans (k _ _)⟩

theorem polarized:All K:=by
  rintro (_|_|_|k)
  · exact neutral _ (effective N e r l)
  · obtain ⟨_,_,B,_⟩:=compact N e r l;exact ⟨B⟩
  · exact ⟨(punctures N e r l).choose⟩
  refine unchanged _ _ (le_antisymm (le_top.trans ((twoGrade N e r l).ge.trans ((K).up (by omega)))) ((K).up (by omega)))

end SharpPeriods.PureRelative
