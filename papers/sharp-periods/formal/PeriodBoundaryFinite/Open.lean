module

public import Mathlib.RingTheory.Etale.Locus
public import PeriodBoundaryTrace.Theorem

@[expose] public section

/-!
# Finite étale injections after localization at the target
-/

namespace SharpPeriods.BoundaryFinite

open Set Function Filter Topology

set_option autoImplicit false

noncomputable section

/-!
## Generic étaleness via separability of fraction fields
-/

section d40fields

open scoped Classical
variable (A B:Type)[CommRing A][CommRing B][IsDomain A][IsDomain B][Algebra A B]
  [FaithfulSMul A B][Algebra.IsAlgebraic A B]

omit [IsDomain A] [FaithfulSMul A B] in
theorem divisible (s:B)(hs:s≠0): ∃r:A,r≠0 ∧ s ∣ algebraMap A B r:=
  (Algebra.IsAlgebraic.isAlgebraic (R:=A) s).exists_nonzero_dvd (mem_nonZeroDivisors_iff_ne_zero.mpr hs)

abbrev K (R:Type)[CommRing R]:=FractionRing R
omit [IsDomain B] [FaithfulSMul A B] [Algebra.IsAlgebraic A B] in
theorem field_alg : Algebra.IsAlgebraic A (K A) :=
  ⟨fun x=>(IsFractionRing.isAlgebraic_iff A (K A) (K A)).mpr (isAlgebraic_algebraMap x)⟩

variable [CharZero A]
theorem fraction : Algebra.FormallyEtale A (K B):=by
  have h:Injective (algebraMap A (K B)):=by
    rw [IsScalarTower.algebraMap_eq A B (K B)]
    exact (IsFractionRing.injective B (K B)).comp (FaithfulSMul.algebraMap_injective A B)
  let g: K A→+*K B:=IsFractionRing.lift h
  let _:=g.toAlgebra
  have : IsScalarTower A (K A) (K B):=IsScalarTower.of_algebraMap_eq fun x=>(IsFractionRing.lift_algebraMap h x).symm
  have:=field_alg B
  have:=Algebra.IsAlgebraic.trans A B (K B)
  have : Algebra.IsAlgebraic (K A) (K B):=
    ⟨fun x=>(IsFractionRing.isAlgebraic_iff A (K A) (K B)).mp (Algebra.IsAlgebraic.isAlgebraic x)⟩
  have :Algebra.FormallyEtale (K A) (K B):=Algebra.FormallyEtale.of_isSeparable _ _
  have :Algebra.FormallyEtale A (K A):=Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  exact Algebra.FormallyEtale.comp A (K A) (K B)

theorem generic : Algebra.IsEtaleAt A (⊥:Ideal B):=by
  let H:=Localization.AtPrime (⊥:Ideal B)
  have eqn:(⊥:Ideal B).primeCompl=nonZeroDivisors B:=by ext x;simp
  have :IsLocalization (nonZeroDivisors B) H:=eqn ▸ inferInstanceAs (IsLocalization (⊥:Ideal B).primeCompl H)
  have:=fraction A B
  exact Algebra.FormallyEtale.of_equiv ((IsLocalization.algEquiv (nonZeroDivisors B) (K B) H).restrictScalars A)

variable [Algebra.FinitePresentation A B]
theorem open_etale:∃r:A,r≠0 ∧ ∀s:A,r∣s → Algebra.Etale A (Localization.Away (algebraMap A B s)):=by
  let x:PrimeSpectrum B:=⟨⊥,inferInstance⟩
  obtain ⟨_,⟨b,rfl⟩,hb,t⟩:=PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show x∈Algebra.etaleLocus A B from generic A B) Algebra.isOpen_etaleLocus
  obtain ⟨r,hr,e⟩:=divisible A B b hb
  refine ⟨r,hr,fun s hs=>Algebra.basicOpen_subset_etaleLocus_iff_etale.mp ?_⟩
  exact fun y hy=>t (fun he=>hy (y.asIdeal.mem_of_dvd (e.trans (map_dvd (algebraMap A B) hs)) he))

end d40fields

/-!
## Simultaneous finiteness after clearing a single denominator
-/

section d40finite

open scoped Classical
variable (A B:Type)[CommRing A][CommRing B][IsDomain A][IsDomain B][Algebra A B]
  [FaithfulSMul A B][Algebra.IsAlgebraic A B]

abbrev loc (r:A):=Localization.awayMapₐ (Algebra.ofId A B) r

theorem remove {C D:Type}[CommRing C][CommRing D][Algebra C D](u:C)(hu:IsUnit u)(x:D)
    (h:IsIntegral C (x*algebraMap C D u)):IsIntegral C x:=by
  obtain ⟨v,hv⟩:=isUnit_iff_exists_inv.mp hu
  exact IsIntegral.of_mul_unit (r:=v) (by rw [←map_mul,mul_comm,hv,map_one]) h

variable [Algebra.FiniteType A B]
omit [IsDomain B][FaithfulSMul A B] in
theorem open_finite:∃r:A,r≠0 ∧ ∀s:A,r∣s → (loc A B s).toRingHom.Finite:=by
  obtain ⟨U,hU⟩:=Algebra.FiniteType.out (R:=A) (A:=B)
  obtain ⟨r,hr,e⟩:=Algebra.IsAlgebraic.exists_integral_multiples A U
  refine ⟨r,hr,fun s hs=>?_⟩
  let C:=Localization.Away s
  let D:=Localization.Away (algebraMap A B s)
  let _ :Algebra C D:=(loc A B s).toRingHom.toAlgebra
  have : IsScalarTower A C D:=IsScalarTower.of_algebraMap_eq fun t=>((loc A B s).commutes t).symm
  have : Algebra.FiniteType A D:=Algebra.FiniteType.trans (S:=B) inferInstance inferInstance
  have : Algebra.FiniteType C D:=Algebra.FiniteType.of_restrictScalars_finiteType A C D
  let g:=IsScalarTower.toAlgHom A B D
  have basic (b:B)(hb:b∈U):IsIntegral C (g b):=by
    apply remove (algebraMap A C r) (IsLocalization.Away.isUnit_of_dvd s hs)
    have h:IsIntegral C (g (r • b)):=((e b hb).algebraMap (B:=D)).tower_top
    rw [map_smul,Algebra.smul_def,IsScalarTower.algebraMap_apply A C D r,mul_comm] at h
    exact h
  have allB (b:B):IsIntegral C (g b):=by
    have h:Algebra.adjoin A (U:Set B)≤((integralClosure C D).restrictScalars A).comap g:=
      Algebra.adjoin_le basic
    rw [hU] at h
    exact h (show b∈(⊤:Subalgebra A B) from trivial)
  have : Algebra.IsIntegral C D:=by
    constructor
    intro x
    obtain ⟨n,b,hb⟩:=IsLocalization.Away.surj (algebraMap A B s) x
    apply remove (algebraMap A C s ^n) ((IsLocalization.Away.algebraMap_isUnit s).pow n)
    rw [map_pow,←IsScalarTower.algebraMap_apply A C D,IsScalarTower.algebraMap_apply A B D,hb]
    exact allB b
  exact (show Module.Finite C D from Algebra.IsIntegral.finite)

end d40finite

/-!
## Finite étale injections after localization at the target
-/

section d40open

open scoped Classical
variable (A B:Type)[CommRing A][CommRing B][IsDomain A][IsDomain B][Algebra A B]
  [FaithfulSMul A B][Algebra.IsAlgebraic A B]

variable [Algebra.FinitePresentation A B][CharZero A][IsNoetherianRing A]
theorem above : ∃r:A,r≠0 ∧ ∀s:A,r∣s → s≠0 →
    (loc A B s).toRingHom.Finite ∧ (loc A B s).toRingHom.Etale ∧ Injective (loc A B s):=by
  obtain ⟨r,hr,h⟩:=open_etale A B
  obtain ⟨t,ht,e⟩:=open_finite A B
  refine ⟨r*t,mul_ne_zero hr ht,fun s hs hs' => ?_⟩
  let C:=Localization.Away s
  let D:=Localization.Away (algebraMap A B s)
  let _ :Algebra C D:=(loc A B s).toRingHom.toAlgebra
  have : IsScalarTower A C D:=IsScalarTower.of_algebraMap_eq fun y=>((loc A B s).commutes y).symm
  have : Module.Finite C D:=e s ((dvd_mul_left _ _).trans hs)
  have : Algebra.Etale A D:=h s ((dvd_mul_right _ _).trans hs)
  have : Algebra.FinitePresentation C D:=Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.FormallyEtale C D:=Algebra.FormallyEtale.localization_base (Submonoid.powers s)
  refine ⟨(inferInstance:Module.Finite C D),(⟨inferInstance,inferInstance⟩:Algebra.Etale C D),?_⟩
  have hn:algebraMap A B s≠0:=(map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hs'
  have hi:Injective (algebraMap B D):=IsLocalization.injective D (powers_le_nonZeroDivisors_of_noZeroDivisors hn)
  intro x y p
  obtain ⟨n,u,hu⟩:=IsLocalization.Away.surj s (x-y)
  have z:algebraMap A D u=0:=by
    rw [IsScalarTower.algebraMap_apply A C D,←hu,map_mul,map_sub,
      show algebraMap C D x=algebraMap C D y from p,sub_self,zero_mul]
  rw [IsScalarTower.algebraMap_apply A B D,map_eq_zero_iff _ hi,
    map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A B)] at z
  rw [z,map_zero] at hu
  exact sub_eq_zero.mp (((IsLocalization.Away.algebraMap_isUnit s).pow n).mul_left_eq_zero.mp hu)

end d40open

end
end SharpPeriods.BoundaryFinite
