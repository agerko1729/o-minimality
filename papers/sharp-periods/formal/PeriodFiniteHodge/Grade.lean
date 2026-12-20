module

public import PeriodFiniteHodge.Filtration
public import PeriodFiniteHodge.Invariant
public import PeriodFiniteHodge.TypeZero

@[expose] public section

/-!
# The single weight grade with its actual integral lattice and rational conjugation
-/

noncomputable section

open Set Function Module
open scoped Classical ComplexOrder

namespace SharpPeriods.FiniteHodge

open CategoryTheory AlgebraicGeometry GeometricPeriods AlgebraicBundle HodgeBundles Hodge.Decomposition
open scoped Schemes AlgebraicGeometry
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P)
variable (a : ℤ) (x : Schemes.Point S) (i : Fin 1)

abbrev grade := gr D.identify (filtration D a) x i
abbrev above := high D.identify (filtration D a) x i
abbrev quotient := (sub D.identify (filtration D a) x i).mkQ
abbrev ofGr := classOf D.identify (filtration D a) x i

def includeHigh : V P x →ₗ[ℂ] above D a x i :=
  LinearMap.codRestrict _ LinearMap.id fun _ => (high_eq D a x i).ge Submodule.mem_top

def map : V P x →ₗ[ℂ] grade D a x i := (quotient D a x i).comp (includeHigh D a x i)

theorem map_eq (v : V P x) : map D a x i v = ofGr D a x i v :=
  (class_mem _ _ ((includeHigh D a x i v).property)).symm

theorem bijective : Bijective (map D a x i) := by
  refine ⟨LinearMap.ker_eq_bot.mp (bot_unique ?_),?_⟩
  · intro v hv
    have he : v ∈ weight D.identify (filtration D a) x i.castSucc :=
      (MixedStrictness.zero_iff D _ x i (includeHigh D a x i v)).mp hv
    rwa [low] at he
  intro v
  obtain ⟨w,rfl⟩ := (sub D.identify (filtration D a) x i).mkQ_surjective v
  exact ⟨w.val,rfl⟩

def identify := LinearEquiv.ofBijective _ (bijective D a x i)
abbrev Z := RationalHodge.graded (weight D.identify (filtration D a) x i.castSucc)
  (above D a x i) (P.lattice.carrier x)

theorem lattice : Z D a x i = (identify D a x i) '' P.lattice.carrier x := by
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w.val,hw,rfl⟩
  rintro ⟨w,hw,rfl⟩
  exact ⟨includeHigh D a x i w,hw,rfl⟩

theorem full : Hodge.Full (Z D a x i) := by
  obtain ⟨n,E,hE⟩ := P.lattice.full x
  refine ⟨n,E.trans (identify D a x i),?_⟩
  rw [lattice,hE,← range_comp]
  rfl

theorem reverse_lattice :
    MapsTo (identify D a x i).symm (Z D a x i) (P.lattice.carrier x) := by
  rw [lattice]
  rintro _ ⟨v,hv,rfl⟩
  rwa [LinearEquiv.symm_apply_apply]

end SharpPeriods.FiniteHodge
