module

public import PeriodDeligneNormalization
public import PeriodDeligneLineExtension

@[expose] public section

/-! # Marked affine curves with rational normalization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNormalizedLine
open DeligneLineBetti DeligneKummer DeligneNormalization RelativeBetti Schemes CategoryTheory
open scoped AffineRings Schemes
variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    {I : Ideal R} {J : Ideal S}

variable {n : ℕ} (P : Poles ℂ n)
theorem domain : IsDomain P.Ring := IsLocalization.Away.isDomain P.Ring P.monic.ne_zero
theorem normal : IsIntegrallyClosed P.Ring := isIntegrallyClosed_of_isLocalization
  P.Ring (Submonoid.powers P.den) (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr P.monic.ne_zero))

def homeomorph : MarkedLine.Line P.a ≃ₜ Schemes.Point (affine P.Ring) :=
  (homeo P).symm.trans (affineHomeo _)

abbrev pair (I : Ideal R) := DeligneModification.pair (cut I)

structure Model (I : Ideal R) where
  n : ℕ
  m : ℕ
  poles : Poles ℂ n
  marks : Marks poles m
  f : R →ₐ[ℂ] poles.Ring
  birational : Normalizes f
  covers : Covers f I
  support : ∀x,(atPoint poles x).comp f∈AffineRings.V I ↔ x∈MarkedLine.marks poles.a marks.b

namespace Model
variable (A : Model I)
abbrev L := MarkedLine.Line A.poles.a
abbrev T := DeligneLineBetti.pair A.marks

theorem membership (x : A.L) :
    (homeomorph A.poles) x∈DeligneModification.mark (pr₁ (specMap A.f) (cut I)) ↔
      x∈MarkedLine.marks A.poles.a A.marks.b := by
  rw [DeligneModification.mark,pull_range]
  change specMap (atPoint A.poles x) ≫ specMap A.f ∈ DeligneModification.mark (cut I) ↔ _
  rw [← spec_comp,cut_iff]
  exact A.support x

def presentation : A.T ≅ DeligneModification.pair (pr₁ (specMap A.f) (cut I)) :=
  DeligneExcision.iso (homeomorph A.poles) (fun x => (A.membership x).symm)

def arrow : A.T ⟶ pair I := A.presentation.hom ≫ DeligneModification.toPair (specMap A.f) (cut I)

theorem eval (x : A.L) : A.arrow.hom.right x=specMap ((atPoint A.poles x).comp A.f) :=
  (spec_comp _ _).symm

theorem integral (k : ℕ) : IsIso ((RelativeBetti.integral k).map A.arrow) := by
  let _ := A.poles.smooth
  have _ := DeligneNormalization.integral_iso A.f I A.birational A.covers k
  rw [arrow,Functor.map_comp]
  infer_instance

end Model

end SharpPeriods.DeligneNormalizedLine


end

/-! ## Logarithmic and weight steps on the original singular pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNormalizedLine
open DeligneLineBetti DeligneKummer DeligneNormalization RelativeBetti Schemes CategoryTheory
open scoped AffineRings Schemes
variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    {I : Ideal R} {J : Ideal S}

namespace Model
variable (A : Model I)
abbrev compare (k : ℕ) := DeligneExcision.dual A.arrow k (A.integral k)
def mixed : DeligneGeometry.Mixed (lattice (pair I) 1) :=
  DeligneTransport.onPair A.arrow 1 (A.integral 1) (DeligneLineHodge.mixed (distinct A.marks))

theorem maps : A.mixed.Maps (DeligneLineHodge.mixed (distinct A.marks)) (RelativeBetti.pull 1 A.arrow) :=
  DeligneTransport.onPair_maps _ _ _ _

theorem graded : DeligneTate.graded A.mixed :=
  DeligneTransport.tate (A.compare 1) A.mixed.full
    (RationalHodge.agrees_fractions _ (DeligneExcision.exact_lattice A.arrow 1 (A.integral 1))) _ (DeligneLineHodge.graded (distinct A.marks))

theorem polarized (k : ℕ) :
    Nonempty (PureDegeneration.Polarized (A.mixed.gr_full (2*(k:ℤ))) (2*k)
      (A.mixed.grF (2*(k:ℤ)))) :=
  PureDegeneration.diagonal_polarized _ _ k (A.graded.2 k)

theorem first : A.mixed.F 1=DeligneTransport.pull (A.compare 1) (DeligneLineHodge.F₁ (distinct A.marks)) := by
  change DeligneTransport.pull (A.compare 1) (DeligneTate.flag (DeligneLineHodge.F₁ (distinct A.marks)) 1)=_
  simp [DeligneTate.flag]

theorem lowest : A.mixed.W 0=DeligneTransport.pull (A.compare 1) (DeligneLineHodge.W₀ (distinct A.marks)) := by
  change DeligneTransport.pull (A.compare 1) (DeligneTate.weight (DeligneLineHodge.W₀ (distinct A.marks)) 0)=_
  simp [DeligneTate.weight]

theorem split : RationalHodge.Rational (lattice (pair I) 1) (A.mixed.F 1) ↔
    ∀ (j : Fin A.m) (i : Fin A.n),
      DeligneLineExtension.Torsion ((A.marks.b j.succ-A.poles.a i)/(A.marks.b 0-A.poles.a i)) := by
  rw [first]
  exact (DeligneTransport.both (A.compare 1) (RationalHodge.agrees_fractions _
    (DeligneExcision.exact_lattice A.arrow 1 (A.integral 1))) _).trans
      (DeligneLineExtension.criterion (distinct A.marks))

theorem simple (E : (DeligneLine.D A.marks).Presentation) (x : Cohomology (pair I) 1) :
    x∈A.mixed.F 1 ↔ ∃z,DeligneLineLog.logarithmic A.poles z ∧
      perfect A.marks E 1 (DeligneLine.classOf A.marks (z,0))=RelativeBetti.pull 1 A.arrow x := by
  rw [first]
  exact DeligneLineHodge.simple A.marks E (RelativeBetti.pull 1 A.arrow x)
end Model

end SharpPeriods.DeligneNormalizedLine


end

/-! ## Constant maps on non-dominant components and lying over -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNormalizedLine
open DeligneLineBetti DeligneKummer DeligneNormalization RelativeBetti Schemes CategoryTheory
open scoped AffineRings Schemes
variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    {I : Ideal R} {J : Ideal S}

variable {n : ℕ} (P : Poles ℂ n)

theorem constant [IsDomain S] (f : P.Ring →ₐ[ℂ] S) (v : P.Ring) (hv : v≠0) (e : f v=0) :
    ∃x : Character P.Ring,(Algebra.ofId ℂ S).comp x=f := by
  have _ := domain P
  obtain ⟨k,p,eq⟩ := IsLocalization.Away.surj P.den v
  have u : IsUnit (P.lift P.den) := IsLocalization.Away.algebraMap_isUnit P.den
  have hp : p≠0 := fun t => (mul_ne_zero hv (u.pow k).ne_zero) (by rw [eq,t,map_zero])
  let t := f P.t
  let g := Algebra.algHom ℂ (Polynomial ℂ) P.Ring
  have h : Polynomial.aeval t=f.comp g := Polynomial.algHom_ext (by rw [Polynomial.aeval_X];rfl)
  have alg : IsAlgebraic ℂ t := by
    refine ⟨p,hp,?_⟩
    rw [h];change f (P.lift p)=0
    rw [← eq,map_mul,e,zero_mul]
  obtain ⟨a,ha⟩ := minpoly.degree_eq_one_iff.mp
    (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible alg.isIntegral))
  have q (i : Fin n) : a≠P.a i := by
    intro r
    apply ((P.unit i).map f).ne_zero
    change f (P.t-P.c (P.a i))=0
    rw [map_sub,f.commutes,← r,ha,sub_self]
  let y : MarkedLine.Line P.a := ⟨a,q⟩
  refine ⟨atPoint P y, IsLocalization.algHom_ext (Submonoid.powers P.den) (Polynomial.algHom_ext ?_)⟩
  change algebraMap ℂ S (atPoint P y P.t)=t
  rwa [at_t]

namespace Model
variable (A : Model I)

theorem lift [IsDomain S] [IsIntegrallyClosed S] (g : R →ₐ[ℂ] S) :
    ∃u:A.poles.Ring →ₐ[ℂ] S,u.comp A.f=g := by
  let _ := domain A.poles
  by_cases hg : Injective g
  · exact (lifting A.f A.birational g hg).exists
  let B := A.poles.Ring
  let _ := A.f.toRingHom.toAlgebra
  have : Module.Finite R B := A.birational.finite
  let J := RingHom.ker g
  have : J.IsPrime := RingHom.ker_isPrime g
  obtain ⟨Q,_,hQ,eQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral J (⊥ : Ideal B)
    (show Ideal.under R (⊥ : Ideal B) ≤ J from fun r hr =>
      (A.birational.inj (hr.trans (map_zero A.f).symm)) ▸ J.zero_mem)
  let _ := hQ
  obtain ⟨r,hr,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show J≠⊥ from fun h => hg ((RingHom.injective_iff_ker_eq_bot _).mpr h))
  let u := Ideal.Quotient.mkₐ ℂ Q
  have zero {r : R} : u (A.f r)=0 ↔ g r=0 := by
    change Ideal.Quotient.mk Q _=0 ↔ r∈J
    rw [Ideal.Quotient.eq_zero_iff_mem,← eQ]
    rfl
  obtain ⟨v,hv⟩ := constant A.poles u (A.f r) (by rw [← map_zero A.f];exact A.birational.inj.ne hn)
    (zero.mpr hr)
  refine ⟨(Algebra.ofId ℂ S).comp v,AlgHom.ext fun r => ?_⟩
  change algebraMap ℂ S (v (A.f r))=g r
  rw [← g.commutes,← sub_eq_zero,← map_sub,← zero,map_sub,A.f.commutes,map_sub,u.commutes]
  exact sub_eq_zero.mpr (DFunLike.congr_fun hv _)
end Model

end SharpPeriods.DeligneNormalizedLine
