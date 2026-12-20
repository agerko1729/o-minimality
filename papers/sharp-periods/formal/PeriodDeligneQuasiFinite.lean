module

public import PeriodDeligneSingularVariation
public import PeriodBoundaryFinite

@[expose] public section

/-! # A principal open in the image of a dominant affine morphism -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneQuasiFinite
open RelativeBetti.Strata (Pt origin projects)
open scoped Polynomial
variable {R S : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
   [CommRing S] [Algebra ℂ S] [Algebra.FiniteType ℂ S] (f:R→ₐ[ℂ]S)

abbrev FiniteFibers := ∀x:Pt R,{y:Pt S | y.comp f=x}.Finite
omit [Algebra.FiniteType ℂ R] in
theorem basic (q:R) (x:Pt R) : origin x ∈ PrimeSpectrum.basicOpen q ↔ x q≠0 := by
  have t := Schemes.principal_mem q x
  rw [Schemes.principal_range] at t
  exact t
variable [IsDomain R] [IsDomain S]
theorem witness (q:R) (h:q≠0) : ∃x:Pt R,x q≠0 := by
  let t : PrimeSpectrum R := ⟨⊥,inferInstance⟩
  let a : ℂ→ₐ[ℂ]R := Algebra.ofId ℂ R
  obtain ⟨x,w,_⟩ := (projects a (W:=↑(PrimeSpectrum.basicOpen q)) (PrimeSpectrum.basicOpen q).isOpen.isLocallyClosed
    (AlgHom.id ℂ ℂ)).mp ⟨t,h,Subsingleton.elim _ _⟩
  exact ⟨x,(basic q x).mp w⟩
omit [IsDomain R] in
theorem contains (h:Injective f) : ∃q:R,q≠0 ∧ ∀x:Pt R,x q≠0 → ∃y:Pt S,y.comp f=x := by
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have := Algebra.FiniteType.isNoetherianRing ℂ R
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℂ R S
  have : f.toRingHom.FinitePresentation := RingHom.finitePresentation_algebraMap.mpr
    (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
  let u : PrimeSpectrum S := ⟨⊥,inferInstance⟩
  let v := PrimeSpectrum.comap f.toRingHom u
  have a : v.asIdeal=⊥ := bot_unique fun _ hp => (map_eq_zero_iff f h).mp hp
  obtain ⟨q,w,b⟩ := Split.generic_open (PrimeSpectrum.isConstructible_range_comap this)
    v a (mem_range_self u)
  refine ⟨q,w,fun x t => ?_⟩
  have a : origin x ∈ PrimeSpectrum.basicOpen q := (basic q x).mpr t
  obtain ⟨y,_,hy⟩ := (projects f (W:=univ) isClosed_univ.isLocallyClosed x).mp (by rw [image_univ];exact b a)
  exact ⟨y,hy⟩

end SharpPeriods.DeligneQuasiFinite


end

/-! ## A transcendental function would give an infinite closed fiber -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneQuasiFinite
open RelativeBetti.Strata (Pt origin projects)
open scoped Polynomial
variable {R S : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
   [CommRing S] [Algebra ℂ S] [Algebra.FiniteType ℂ S] (f:R→ₐ[ℂ]S)

variable [IsDomain R] [IsDomain S]
theorem algebraic (u:FiniteFibers f) : BoundaryFinite.Algebraic f := by
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have : Algebra.FiniteType ℂ R[X] := Algebra.FiniteType.trans (S:=R) inferInstance inferInstance
  refine ⟨fun a => ?_⟩
  by_contra hn
  let g := Polynomial.aevalTower f a
  have t : Injective g := by
    intro v w eq
    by_contra h
    exact hn ⟨v-w,sub_ne_zero.mpr h,by rw [map_sub]; exact sub_eq_zero.mpr eq⟩
  obtain ⟨q,hq,e⟩ := contains g t
  obtain ⟨x,hx⟩ := witness q hq
  let y := x.comp Polynomial.CAlgHom
  let b := Polynomial.map y.toRingHom q
  have value (z:ℂ) : Polynomial.aevalTower y z q=b.eval z :=
    Polynomial.eval₂_eq_eval_map _
  have v : Polynomial.aevalTower y (x Polynomial.X)=x := by
    ext <;> simp [y]
  have w : b≠0 := by
    intro h
    apply hx
    rw [←v,value,h,Polynomial.eval_zero]
  have all : (univ:Set ℂ)⊆{z | b.IsRoot z}∪(fun r:Pt S => r a) '' {r | r.comp f=y} := by
    intro z _
    by_cases h:b.IsRoot z
    · exact Or.inl h
    obtain ⟨r,hr⟩ := e (Polynomial.aevalTower y z) (by rw [value];exact h)
    refine Or.inr ⟨r,?_,?_⟩
    · apply AlgHom.ext
      intro l
      simpa [g] using DFunLike.congr_fun hr (Polynomial.C l)
    simpa [g] using DFunLike.congr_fun hr Polynomial.X
  exact infinite_univ ((Polynomial.finite_setOfPred_isRoot w).union ((u y).image _) |>.subset all)

end SharpPeriods.DeligneQuasiFinite


end

/-! ## A common étale window including components that vanish on it -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneQuasiFinite
open RelativeBetti.Strata (Pt origin projects)
open scoped Polynomial
variable {R S : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
   [CommRing S] [Algebra ℂ S] [Algebra.FiniteType ℂ S] (f:R→ₐ[ℂ]S)

open AlgebraicGeometry
abbrev Step (a:R) := IsFinite (Schemes.specMap (BoundaryFinite.restrict f a)).left ∧
  Etale (Schemes.specMap (BoundaryFinite.restrict f a)).left

variable [IsDomain R] [IsDomain S]
theorem existence (h:FiniteFibers f) : ∃a:R,a≠0 ∧ ∀b:R,a∣b → b≠0 → Step f b := by
  by_cases hi:Injective f
  · obtain ⟨a,ha,hg⟩ := BoundaryFinite.open_cover f hi (algebraic f h)
    exact ⟨a,ha,fun b e d => ⟨(hg b e d).finite,(hg b e d).etale⟩⟩
  obtain ⟨v,w,e,r⟩ := not_injective_iff.mp hi
  refine ⟨v-w,sub_ne_zero.mpr r,fun b hb _ => ?_⟩
  obtain ⟨d,rfl⟩ := hb
  let a := (v-w)*d
  have t:f a=0 := by simp only [a,map_mul,map_sub,e,sub_self,zero_mul]
  have : Subsingleton (Schemes.Away (f a)) := by
    obtain ⟨w,r⟩ := isUnit_iff_exists_inv.mp (IsLocalization.Away.algebraMap_isUnit (S:=Schemes.Away (f a)) (f a))
    exact subsingleton_of_zero_eq_one (by simpa only [show algebraMap S (Schemes.Away (f a)) (f a)=0 from (congrArg _ t).trans (map_zero _),zero_mul] using r)
  have : IsEmpty (Schemes.affine (Schemes.Away (f a))).left := inferInstanceAs (IsEmpty (PrimeSpectrum (Schemes.Away (f a))))
  change Step f a
  exact ⟨inferInstance,inferInstance⟩

def Claims := ∀ {R S : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
   [CommRing S] [Algebra ℂ S] [Algebra.FiniteType ℂ S] (f:R→ₐ[ℂ]S) [IsDomain R] [IsDomain S],
   FiniteFibers f → ∃a:R,a≠0 ∧ ∀b:R,a∣b → b≠0 → Step f b
theorem verified : Claims := @existence

end SharpPeriods.DeligneQuasiFinite
