module

public import PeriodDeligneProperExtension

@[expose] public section

/-! # An integral smooth curve has infinitely many complex points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePunctures
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
variable {X:Space} [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
local instance : Smooth X.hom := PureIntrinsic.regular X
open RelativeBetti.Strata (Pt)
variable {A:Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsDomain A]
theorem many (d:Algebra.trdeg ℂ A=1) : Infinite (Pt A) := by
  by_contra! h
  have := Fintype.ofFinite (Pt A)
  have e : Surjective (algebraMap ℂ A) := by
    intro a
    by_contra! k
    have n : (∏x:Pt A,(algebraMap ℂ A (x a)-a)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      (fun _ _ => sub_ne_zero.mpr (k _))
    obtain ⟨y,b⟩ := DeligneQuasiFinite.witness _ n
    rw [map_prod] at b
    exact b (Finset.prod_eq_zero (Finset.mem_univ y) (by simp))
  have v : Algebra.IsIntegral ℂ A := ⟨fun x => by obtain ⟨z,rfl⟩ := e x;exact isIntegral_algebraMap⟩
  exact one_ne_zero (d.symm.trans trdeg_eq_zero)

theorem points : Infinite (Point X) := by
  let x : X.left := Classical.arbitrary _
  obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open (mem_univ x) isOpen_univ
  let C := Chart.fromOpen U hU
  have : Nonempty (affine C.ring).left := by
    have : x∈C.support := by rw [show C.support=U from hU.range_fromSpec];exact hx
    exact ⟨this.choose⟩
  have := DeligneLocalCurve.localRing C
  have h : SmoothOfRelativeDimension 1 (affine C.ring).hom := by
    rw [←C.enter.w]
    exact inferInstanceAs (SmoothOfRelativeDimension (0+1) (C.enter.left≫X.hom))
  have : Infinite (Pt C.ring) := many (by rw [PureIntrinsic.degree,PureIntrinsic.smooth h];simp)
  exact Infinite.of_injective (fun y:Pt C.ring => along C.enter (specMap y))
    (fun _ _ e => spec_inj ((along_embedding _).injective e))
end SharpPeriods.DelignePunctures


end

/-! ## Finiteness of proper closed subsets -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePunctures
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
variable {X:Space} [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
local instance : Smooth X.hom := PureIntrinsic.regular X
theorem zeroLocus {A:Type} [CommRing A] [IsDedekindDomain A] {U:Set (PrimeSpectrum A)}
    (h:IsClosed U) (d:U≠univ) : U.Finite := by
  obtain ⟨u,rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus U).mp h
  have e : Ideal.span u≠⊥ := by
    intro a
    refine d (eq_univ_of_forall (fun x => (PrimeSpectrum.mem_zeroLocus x u).mpr ?_))
    rw [←Ideal.span_le,a]
    exact bot_le
  apply Set.Finite.of_finite_image (f:=PrimeSpectrum.asIdeal) _ (fun x _ y _ a => PrimeSpectrum.ext a)
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing A (Ideal.span u)).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  exact Ideal.mem_minimalPrimes_of_ne_bot e (Ideal.span_le.mpr ((PrimeSpectrum.mem_zeroLocus ..).mp hx))

theorem chart (C:Chart X) {U:Set X.left} (h:IsClosed U) (d:U≠univ) : (C.support∩U).Finite := by
  change (range C.enter.left∩U).Finite
  rw [inter_comm,←image_preimage_eq_inter_range]
  apply Set.Finite.image
  cases isEmpty_or_nonempty (affine C.ring).left
  · exact toFinite _
  have := DeligneLocalCurve.localRing C
  apply zeroLocus (h.preimage C.enter.left.continuous)
  intro e
  have k : C.support⊆U := by rintro x ⟨y,rfl⟩;exact show y∈C.enter.left ⁻¹' U from e.symm ▸ mem_univ y
  exact d (univ_subset_iff.mp (by rw [←(C.support_open.dense (range_nonempty _)).closure_eq];exact closure_minimal k h))

theorem closed [CompactSpace X.left] {U:Set X.left} (h:IsClosed U) (d:U≠univ) :
    U.Finite := by
  obtain ⟨c,hc⟩ := h.isCompact.elim_finite_subcover (fun C:Chart X => C.support) Chart.support_open (by
    intro x _
    obtain ⟨_,⟨V,hV,rfl⟩,hx,_⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open (mem_univ x) isOpen_univ
    apply mem_iUnion.mpr
    exact ⟨Chart.fromOpen V hV,(show (Chart.fromOpen V hV).support=V from hV.range_fromSpec).symm ▸ hx⟩)
  refine (c.finite_toSet.biUnion (fun C _ => chart C h d)).subset ?_
  intro x hx
  obtain ⟨C,a,b⟩ := mem_iUnion₂.mp (hc hx)
  exact mem_iUnion₂.mpr ⟨C,a,b,hx⟩
end SharpPeriods.DelignePunctures


end

/-! ## Finite complements and arbitrary closed markings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePunctures
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
variable {X:Space} [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
local instance : Smooth X.hom := PureIntrinsic.regular X
theorem inhabited (M:Finset (Point X)) : Nonempty (PureComplement.scheme M).left := by
  have := points (X:=X)
  obtain ⟨x,h⟩ := M.finite_toSet.exists_notMem
  exact ⟨origin ((PureComplement.points M).symm ⟨x,h⟩)⟩
theorem mark [CompactSpace X.left] {Y:Space} (i:Y⟶X) [IsClosedImmersion i.left] :
    (range (along i)).Finite ∨ range (along i)=univ := by
  by_cases h : range i.left=univ
  · right
    have : AlgebraicGeometry.Surjective i.left := ⟨range_eq_univ.mp h⟩
    have : IsIso i.left := isIso_of_isClosedImmersion_of_surjective i.left
    refine eq_univ_of_forall fun x => (origin_mem ..).mpr ?_
    rw [h];trivial
  left
  apply Set.Finite.of_finite_image (f:=origin) _ origin_injective.injOn
  refine (closed i.left.isClosedEmbedding.isClosed_range h).subset ?_
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨origin x,rfl⟩

structure Claims : Prop where
  infinite : ∀(X:Space) [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom],
    Infinite (Point X)
  closed : ∀(X:Space) [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
    [CompactSpace X.left] (U:Set X.left), IsClosed U → U≠univ → U.Finite
  marked : ∀(X Y:Space) [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
    [CompactSpace X.left] (i:Y⟶X) [IsClosedImmersion i.left],
    (range (along i)).Finite ∨ range (along i)=univ
theorem verified : Claims := ⟨fun _ _ _ => points,fun _ _ _ _ _ => closed,fun _ _ _ _ _ i _ => mark i⟩
end SharpPeriods.DelignePunctures
