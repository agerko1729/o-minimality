module

public import PeriodPureTate
public import PeriodPureExact
public import PeriodPureComplement
public import PeriodPureThirdKind

@[expose] public section

/-! # The logarithmic Hodge filtration and meridian exactness -/

noncomputable section
open CategoryTheory Function Set
open scoped Topology Classical ComplexOrder
namespace SharpPeriods.PureOpen
open PureDisk PureCup PureMarks PureTate RationalHodge PureDegeneration
open PureLogarithm (flag)
variable {X:TopCat.{0}} {A:Atlas X} {M:Finset X} (S:System A M)

def one {V:Type}[AddCommGroup V][Module ℂ V](U:Submodule ℂ V)(p:ℤ):=
  if p≤0 then ⊤ else if p=1 then U else ⊥

theorem down {V:Type}[AddCommGroup V][Module ℂ V](U:Submodule ℂ V):Antitone (one U):=by
  intro i j p
  unfold one
  split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega

theorem decay (V:Type)[AddCommGroup V][Module ℂ V]:Antitone (step V):=by
  intro i j p
  unfold step
  split_ifs <;> first | exact le_rfl | exact le_top | omega

abbrev F (A:Atlas X)(M:Finset X):=one (flag A M)
abbrev W (M:Finset X):=PureExact.W (res M).range
abbrev L (X:TopCat.{0}):=RelativeBetti.lattice (P X) 1

variable [T2Space X] [CompactSpace X]

def period:H M→ₗ[ℂ]Plane M:= S.periods.codRestrict _ (PureResidues.total S)
def Complete:=∀v:Plane M,∃x∈flag A M,period S x=v

theorem exact_ker:(period S).ker=(res M).range:=by
  rw [←S.kernel];ext x
  exact ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩

include S in
omit [CompactSpace X] in
theorem low (p:ℤ):(F A M p).comap (res M)=one (periods A) p:=by
  unfold F one
  split_ifs
  · exact Submodule.comap_top _
  · exact PureLogarithm.strict S
  rw [Submodule.comap_bot,LinearMap.ker_eq_bot.mpr S.injection]

variable (c:Complete S)

include c
theorem onto :Surjective (period S):=by intro v;obtain ⟨x,_,h⟩:=c v;exact ⟨x,h⟩

theorem full_image :(flag A M).map (period S)=⊤:=top_unique fun v _=>c v

theorem high (p:ℤ):(F A M p).map (period S)=step (Plane M) p:=by
  unfold F one step
  split_ifs
  · rw [Submodule.map_top,LinearMap.range_eq_top.mpr (onto S c)]
  · omega
  · exact full_image S c
  · omega
  · omega
  exact Submodule.map_bot _

end SharpPeriods.PureOpen
