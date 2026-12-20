module

public import PeriodPureRelative.Relative

@[expose] public section

/-! # Functoriality on relative open curves -/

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

def base:Mixed (PureOpen.L (Space M)):=
  fromSteps _ r.mixed (by
    intro j hj
    interval_cases j
    · exact DeligneTate.rational_bot
    · exact r.rational
    exact DeligneTate.rational_top (full (Space M)))

theorem start:(base r).W 0=⊥:=rfl
theorem middle:(base r).W 1=(res M).range:=rfl
theorem last:(base r).W 2=⊤:=rfl
theorem steps:(base r).F=PureOpen.F A M:=rfl

variable [DiscreteTopology N]
theorem input:PureEndpoint.Input (L:=L N) (base r) (projection N e) (flag A N e):=
  ⟨integral N e,onto N e,start r,rfl,image N e,faithful N e⟩

variable (l:Hodge.Full (L N))
def structureOne:Mixed (L N):=PureEndpoint.mixed l (input N e r)

theorem weights (n:ℤ):(structureOne N e r l).W n=
    if n<0 then ⊥ else if n=0 then (strip N 1).ker
    else if n=1 then (res M).range.comap (projection N e) else ⊤:=by
  change PureEndpoint.W (base r) (projection N e) n=_
  unfold PureEndpoint.W
  split_ifs with a b c
  · rfl
  · rw [b,start,Submodule.comap_bot,kernel]
  · rw [c,middle]
  rw [top_unique ((last r).ge.trans ((base r).up (show 2≤n by omega))),Submodule.comap_top]

theorem hodge:(structureOne N e r l).F=PureOpen.one (flag A N e):=rfl
theorem effective:DeligneEffective.Effective (structureOne N e r l):=PureEndpoint.ready ..

include r in
theorem dimension:Module.finrank ℂ (flag A N e)=PureOpen.genus A+(M.card-1):=by
  let U:=flag A N e
  let f:=(projection N e).domRestrict U
  have d:Injective f:=LinearMap.ker_eq_bot.mp (bot_unique (fun x hx=>Subtype.ext
    (Submodule.disjoint_def.mp (faithful (A:=A) N e) _ x.prop hx)))
  rw [←r.forms,←image (A:=A) N e,←LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj d]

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

variable {X' Y':TopCat.{0}} {B:Atlas X'} {M':Finset X'} (N':Set Y') (e':Y'≃ₜSpace M')
    (p:C(X,X')) (φ:pair N⟶pair N')
abbrev square:=∀y:Y,embedding e' (Cycles.Chains.underlying φ y)=p (embedding e y)

variable {N N' e e' p φ}(d:square N e N' e' p φ)

include d in
theorem interior:MapsTo p (W M) (W M'):=by
  intro x hx
  let y:=e.symm ⟨x,hx⟩
  have t:embedding e y=x:=congrArg Subtype.val (e.apply_symm_apply _)
  rw [←t,←d]
  exact (e' _).prop

include d in
theorem Reads.pull {v:V N'}{f:Raw X' 1}(h:Reads N' e' f v):Reads N e (PureLocal.pull p f) (RelativeBetti.pull 1 φ v):=by
  have k:=DeligneRelativeCup.Reads.pre h φ
  have q:pre φ (take e' f)=take e (PureLocal.pull p f):=by
    funext σ
    apply congrArg f
    ext x
    exact d (σ x)
  rwa [q] at k

theorem representative (u:V N):∃f:Raw X 1,Reads N e f u:=by
  obtain ⟨g,k⟩:=DeligneRelativeCup.exists_rep u
  let v:Raw (Space M) 1:=PureLocal.pull (X:=Y) (Y:=Space M) e.symm g
  have q:take e (up v)=g:=by
    change PureLocal.pull (X:=Space M) (Y:=Y) e (raw (W M) (up v))=_
    rw [raw_up];funext σ;apply congrArg g;ext x;exact e.symm_apply_apply _
  exact ⟨up v,show DeligneRelativeCup.Reads (take e (up v)) u from q.symm ▸ k⟩

theorem natural (u:V N'):projection N e (RelativeBetti.pull 1 φ u)=
    PureRamified.map (interior d) (projection N' e' u):=by
  obtain ⟨f,h⟩:=representative (e:=e') u
  exact PureCup.unique (Reads.lower (Reads.pull d h)) (PureRamified.read (interior d) (Reads.lower h))

include d in
theorem pull_flag [T1Space X](h:PureRamified.Holomorphic A B p):
    flag B N' e'≤(flag A N e).comap (RelativeBetti.pull 1 φ):=by
  rintro _ ⟨f,k,r⟩
  exact ⟨_,Reads.pull d k,PureRamified.pull h (interior d) r⟩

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

variable {X' Y':TopCat.{0}} {B:Atlas X'} {M':Finset X'} (N':Set Y') (e':Y'≃ₜSpace M')
    (p:C(X,X')) (φ:pair N⟶pair N')

variable {N N' e e' p φ}(d:square N e N' e' p φ)

open RelativeBetti (HZ)
variable [T2Space X][CompactSpace X][T2Space X'][CompactSpace X']
    [Module.Finite ℤ (HZ (P X) 1)] [Module.Finite ℤ (HZ (P (Space M)) 1)]
    [Module.Finite ℤ (HZ (P X') 1)] [Module.Finite ℤ (HZ (P (Space M')) 1)]
    {S:System A M}(r:PureOpen.Result S) {T:System B M'}(s:PureOpen.Result T)
    [DiscreteTopology N][DiscreteTopology N'](l:Hodge.Full (L N))(l':Hodge.Full (L N'))

include d in
theorem morphism (a:PureRamified.Holomorphic A B p):
    (structureOne N' e' s l').Maps (structureOne N e r l) (RelativeBetti.pull 1 φ) where
  rational _ h:=RationalHodge.integral _ (RelativeBetti.integral_pull _ _ h)
  weight n:=by
    rw [weights,weights]
    split_ifs
    · exact bot_le
    · rw [←kernel N e,←kernel N' e']
      intro x hx
      change projection N e (RelativeBetti.pull 1 φ x)=0
      rw [natural d,show projection N' e' x=0 from hx,map_zero]
    · rintro x ⟨y,hy⟩
      change projection N e (RelativeBetti.pull 1 φ x)∈(res M).range
      rw [natural d,←hy,PureRamified.res_eq]
      exact ⟨_,rfl⟩
    rw [Submodule.comap_top]
  hodge j:=by
    rw [hodge,hodge];unfold PureOpen.one
    split_ifs
    · rw [Submodule.comap_top]
    · exact pull_flag d a
    exact bot_le

end SharpPeriods.PureRelative
