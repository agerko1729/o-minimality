module

public import PeriodPureOpen.Steps

@[expose] public section

/-! # Cohomology, conjugation and polarization on both weight grades -/

noncomputable section
open CategoryTheory Function Set
open scoped Topology Classical ComplexOrder
namespace SharpPeriods.PureOpen
open PureDisk PureCup PureMarks PureTate RationalHodge PureDegeneration
open PureLogarithm (flag)
variable {X:TopCat.{0}} {A:Atlas X} {M:Finset X} (S:System A M)

open RelativeBetti (HZ)
open PureRiemann (full Oriented Z2 pair)
variable [T2Space X][CompactSpace X]
    [Module.Finite ℤ (HZ (P X) 1)] [Module.Finite ℤ (HZ (P (Space M)) 1)]
    (c:Complete S)

include S in
omit [T2Space X][CompactSpace X][Module.Finite ℤ (HZ (P (Space M)) 1)] in
theorem rational : Rational (L (Space M)) (res M).range:=
  PureExact.rational _ (full X) (fun x p=>(S.lattice x).mpr p)

include c in
theorem lattice :Hodge.Full (period S '' L (Space M)):=
  PureExact.image _ _ (full X) (full (Space M)) (exact_ker S) (fun x p=>(S.lattice x).mpr p) (onto S c)

theorem conjugate (u:Plane M)(i:M):
    (RationalHodge.conjugate (lattice S c) u).val i=star (u.val i):=by
  have a:=PureExact.real (period S) (full (Space M)) (lattice S c) (fun x p=>⟨x,p,rfl⟩)
  obtain ⟨x,rfl⟩:=onto S c u
  have h:period S (RationalHodge.conjugate (full (Space M)) x)=RationalHodge.conjugate (lattice S c) (period S x):=a x
  rw [←h,←PureCup.real]
  exact S.real x i

def tate :Polarized (lattice S c) 2 (step (Plane M)):=
  PureTate.tate (PureTate.positive (lattice S c) (Plane M).subtype Subtype.val_injective
    (by rintro _ ⟨x,p,rfl⟩ i;exact S.integers p i) (conjugate S c))

variable {z:Z2 X}(j:Oriented (periods A) z)
def compact :Polarized (full X) 1 (one (periods A)):=
  j.2.polarization _ (fun _ h=>ite_eq_left h) rfl (fun p h=>by
    rw [one,ite_eq_right (show ¬p≤0 by omega),ite_eq_right (show p≠1 by omega)])

include c j in
theorem grade :
    PureExact.Conclusion (res M) (period S) (full X) (full (Space M)) (lattice S c)
      (down (flag A M)) 1 (compact j) (tate S c):=
  PureExact.graded _ _ _ _ _ (down (periods A)) (down (flag A M)) (decay _) 1
    (compact j) (tate S c) S.injection (exact_ker S) (onto S c) S.lattice
    (low S) (high S c) ⟨⟨0,rfl⟩,⟨2,rfl⟩⟩

end SharpPeriods.PureOpen
end

noncomputable section
open CategoryTheory Function Set
open scoped Topology Classical ComplexOrder
namespace SharpPeriods.PureOpen
open PureDisk PureCup PureMarks PureTate RationalHodge PureDegeneration
open PureLogarithm (flag)
variable {X:TopCat.{0}} {A:Atlas X} {M:Finset X} (S:System A M)

open RelativeBetti (HZ)
open PureRiemann (full Oriented Z2 pair)
variable [T2Space X][CompactSpace X]
    [Module.Finite ℤ (HZ (P X) 1)] [Module.Finite ℤ (HZ (P (Space M)) 1)]
    (c:Complete S)

abbrev genus (A:Atlas X):=Module.finrank ℂ (periods A)

structure Result :Prop where
  injective :Injective (res M)
  kernel :(period S).ker=(res M).range
  surjective :Surjective (period S)
  low : ∀j,(F A M j).comap (res M)=one (periods A) j
  high : ∀j,(F A M j).map (period S)=step (Plane M) j
  betti :Module.finrank ℂ (H M)=2*genus A+(M.card-1)
  forms :Module.finrank ℂ (flag A M)=genus A+(M.card-1)
  integral :∀x,res M x∈L (Space M)↔x∈L X
  lattice :Hodge.Full (period S '' L (Space M))
  rational :Rational (L (Space M)) (res M).range
  mixed :(PureExact.flags (full (Space M)) (down (flag A M))).Mixed (W M) 1 2
  first :∃z:Z2 X,Oriented (periods A) z ∧
    ∃D:Polarized (quotient (full (Space M)) (res M).range rational).1 1 (PureExact.lower (res M).range (F A M)),
    ∀x y,D.H.B ((res M).rangeRestrict x) ((res M).rangeRestrict y)=pair z x y
  last :∃D:Polarized (quotient (full (Space M)) (res M).range rational).2 2 (PureExact.upper (res M).range (F A M)),
    ∀x y,D.H.B ((res M).range.mkQ x) ((res M).range.mkQ y)=∑i,S.periods x i*S.periods y i

include c in
theorem result {z:Z2 X}(j:Oriented (periods A) z):Result S:=by
  have:=RationalHodge.finite (full (Space M))
  have d:=grade S c j
  have k:Module.finrank ℂ (Plane M)=M.card-1:=by rw [PureTate.dimension,Fintype.card_coe]
  refine ⟨S.injection,exact_ker S,onto S c,low S,high S c,?_,?_,S.lattice,lattice S c,
    d.rational,d.flags,⟨z,j,d.lower⟩,d.upper⟩
  · rw [PureExact.dimension _ _ S.injection (exact_ker S) (onto S c),j.2.half,k]
  rw [PureExact.rank _ _ S.injection (exact_ker S) (onto S c) _ (full_image S c),PureLogarithm.strict S,k]

end SharpPeriods.PureOpen
