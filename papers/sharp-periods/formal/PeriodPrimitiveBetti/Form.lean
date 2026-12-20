module

public import PeriodKashiwaraPrimitive.Theorem
public import PeriodSaitoInvariant.Theorem

@[expose] public section

/-!
# The geometric pairing of the original rational polarization in nearby coordinates
-/

noncomputable section

namespace SharpPeriods.PrimitiveBetti

open Set Function AlgebraicGeometry GeometricPeriods DeligneGeometry
open MixedComparison (V)
open MixedFlags (betti)
open MixedSubobjects (ofMixed)
open RationalHodge (fractions)
open AdmissibleBetti (NC)
open scoped Schemes Classical ComplexOrder
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (s : Schemes.Point S) (i : Fin l)


abbrev flags := betti T.W T.G T.a
abbrev data : MixedComparison.Data P T.n := ⟨flags T,T.graded⟩
def original {n : Fin l → ℕ} (R : MixedComparison.Data P n) (s : Schemes.Point S) (i : Fin l) (x y : V P s) :=
  (R.2.H s i).form (R.1.cls s i x) (R.1.cls s i y)
abbrev value := original (data T) s i
abbrev upper := T.W i.succ s

theorem linear (x : V P s) (m : x∈upper T s i) :
    (flags T).cls s i x=((flags T).low s i).mkQ ⟨x,m⟩ := dite_eq_left m

theorem compare (x y : V P s) (m : x∈upper T s i) (v : y∈upper T s i) :
    ((SchmidGeometric.variation T D h).fibre s).form i x y=value T s i x y := by
  let R := MixedFlags.graded T D h
  have j : MixedComparison.data R=data T := (MixedFlags.realizes T D h).2
  change _=original (data T) _ _ _ _
  rw [← j]
  have m' : x∈(MixedComparison.data R).1.high s i := by rw [j];exact m
  have v' : y∈(MixedComparison.data R).1.high s i := by rw [j];exact v
  unfold original MixedComparison.Flags.cls
  rw [dite_eq_left m',dite_eq_left v']
  exact (R.induces s i).pairing ⟨x,m'⟩ ⟨y,v'⟩

theorem rational_cls (x : V P s) (m : x∈upper T s i) (q : x∈fractions (P.lattice.carrier s)) :
    (flags T).cls s i x∈RationalHodge.Q (data T) s i := by
  rw [linear T s i x m]
  exact ⟨_,q,rfl⟩

theorem rational_value (x y : V P s) (a : x∈upper T s i) (b : y∈upper T s i)
    (u : x∈fractions (P.lattice.carrier s)) (v : y∈fractions (P.lattice.carrier s)) :
    ∃ w:ℚ,value T s i x y=Complex.I^(T.n i) * (w:ℂ) := by
  have x' := rational_cls T s i x a u
  have y' := rational_cls T s i y b v
  obtain ⟨w,e⟩ := T.rational.values _ _ _ x' _ y'
  refine ⟨w,?_⟩
  change Complex.I^_ * ((T.graded.H s i).B ((T.graded.H s i).conjugate ((flags T).cls s i x)) ((flags T).cls s i y))=_
  rw [T.rational.conjugation _ _ _ x',e]


end SharpPeriods.PrimitiveBetti
