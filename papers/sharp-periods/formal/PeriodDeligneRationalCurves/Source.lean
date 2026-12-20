module

public import PeriodDeligneNormalizedLine

@[expose] public section

/-! # Finite markings and rational normalization without prescribed coordinates -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRationalCurves
open DeligneLineBetti DeligneKummer DeligneNormalization DeligneNormalizedLine
open Schemes CategoryTheory
open scoped AffineRings Schemes
variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    {I : Ideal R} {J : Ideal S}

abbrev Points (R : Type) [CommRing R] [Algebra ℂ R] := Schemes.Point (affine R)
abbrev locus (I : Ideal R) := DeligneModification.mark (cut I)
structure Chart (R : Type) [CommRing R] [Algebra ℂ R] where
  n : ℕ
  P : Poles ℂ n
  f : R →ₐ[ℂ] P.Ring
  birational : Normalizes f

def chart (A : Model I) : Chart R := ⟨A.n,A.poles,A.f,A.birational⟩

variable {n : ℕ} (P : Poles ℂ n)
theorem point : Nonempty (MarkedLine.Line P.a) := by
  obtain ⟨x,hx⟩ := (finite_range P.a).exists_notMem
  exact ⟨⟨x,fun i e => hx ⟨i,e.symm⟩⟩⟩

theorem roots (v : P.Ring) (hv : v≠0) : {x : MarkedLine.Line P.a | atPoint P x v=0}.Finite := by
  let _ := domain P
  obtain ⟨k,p,eq⟩ := IsLocalization.Away.surj P.den v
  have u : IsUnit (P.lift P.den) := IsLocalization.Away.algebraMap_isUnit P.den
  have hp : p≠0 := fun t => (mul_ne_zero hv (u.pow k).ne_zero) (by rw [eq,t,map_zero])
  apply ((Polynomial.finite_setOfPred_isRoot hp).preimage
    (Subtype.val_injective (p:=MarkedLine.domain P.a)).injOn).subset
  intro x hx
  change p.eval x.val=0
  rw [← poly_at,← eq,map_mul,hx,zero_mul]

theorem listing (U : Set (MarkedLine.Line P.a)) (hu : U.Finite) (he : U.Nonempty) :
    ∃ (m : ℕ) (M : Marks P m),MarkedLine.marks P.a M.b=U := by
  let _ := hu.fintype
  let _ := he.to_subtype
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=U)).ne'
  let g : Fin (m+1) ≃ U := (Fintype.equivFinOfCardEq hm).symm
  let b (i) := (g i).val.val
  have d : Injective b := Subtype.val_injective.comp (Subtype.val_injective.comp g.injective)
  let M : Marks P m := ⟨b,fun i j e => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (d.ne e)),
    fun i j => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((g j).val.prop i))⟩
  refine ⟨m,M,Set.ext fun x => ?_⟩
  constructor
  · rintro ⟨j,hj⟩;rw [show x=(g j).val from Subtype.ext hj];exact (g j).prop
  intro hx
  exact ⟨g.symm ⟨x,hx⟩,congrArg (fun y:U => y.val.val) (g.apply_symm_apply ⟨x,hx⟩).symm⟩

end SharpPeriods.DeligneRationalCurves


end

/-! ## Auxiliary markings covering the conductor -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRationalCurves
open DeligneLineBetti DeligneKummer DeligneNormalization DeligneNormalizedLine
open Schemes CategoryTheory
open scoped AffineRings Schemes
variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    {I : Ideal R} {J : Ideal S}

namespace Chart
variable (E : Chart R)
abbrev line := MarkedLine.Line E.P.a
def image (x : E.line) : Points R := specMap ((atPoint E.P x).comp E.f)

theorem finite_lifts (h : I≠⊥) : (E.image ⁻¹' locus I).Finite := by
  obtain ⟨r,hr,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have e : E.f r≠0 := by rw [← map_zero E.f];exact E.birational.inj.ne hz
  exact (roots E.P _ e).subset (fun x hx => (cut_iff _ _).mp hx hr)

theorem make (d : Covers E.f I) (t : (E.image ⁻¹' locus I).Finite)
    (u : (E.image ⁻¹' locus I).Nonempty) : ∃A:Model I,chart A=E := by
  obtain ⟨m,M,eq⟩ := listing E.P _ t u
  let A : Model I :=
    ⟨_,_,_,M,E.f,E.birational,d,fun x => by rw [eq];exact (cut_iff _ _).symm⟩
  exact ⟨A,rfl⟩

theorem anchor : ∃(I : Ideal R) (A : Model I),chart A=E := by
  let _ := domain E.P
  obtain ⟨x⟩ := point E.P
  obtain ⟨r,hr,hz⟩ := DeligneNormalization.nonzero E.f E.birational
  let v := E.P.lift (Polynomial.X-Polynomial.C x.val)
  have hv : v≠0 := by
    rw [← map_zero E.P.lift]
    exact E.P.injective.ne (Polynomial.X_sub_C_ne_zero _)
  obtain ⟨a,ha⟩ := hr v
  change E.f a=E.f r*v at ha
  have hc : a∈conductor E.f := by
    intro w;rw [ha,mul_assoc];exact hr (v*w)
  have he : a≠0 := fun g => mul_ne_zero
    (show E.f r≠0 by rw [← map_zero E.f];exact E.birational.inj.ne hz) hv (by rw [← ha,g,map_zero])
  let I := Ideal.span {a}
  have hi : I≠⊥ := fun t => he (show a∈(⊥:Ideal R) from t ▸ Ideal.subset_span (mem_singleton a))
  use I
  apply E.make (fun _ h => (Ideal.span_singleton_le_iff_mem _).mpr (h hc)) (E.finite_lifts hi)
  refine ⟨x,(cut_iff I _).mpr ((Ideal.span_singleton_le_iff_mem _).mpr ?_)⟩
  change atPoint E.P x (E.f a)=0
  rw [ha,map_mul,show atPoint E.P x v=0 by rw [show v=E.P.lift _ from rfl,poly_at];simp,mul_zero]

theorem onto : Surjective E.image := by
  obtain ⟨I,A,rfl⟩ := E.anchor
  intro x
  obtain ⟨y,rfl⟩ := (affineHomeo R).surjective x
  obtain ⟨z,e⟩ := A.lift y
  refine ⟨coord A.poles z,?_⟩
  change specMap ((atPoint A.poles (coord A.poles z)).comp A.f)=specMap y
  rw [inverse,e]

include E in
theorem finite_locus (h : I≠⊥) : (locus I).Finite := by
  rw [← E.onto.image_preimage (locus I)]
  exact (E.finite_lifts h).image _

end Chart

end SharpPeriods.DeligneRationalCurves


end

/-! ## Simultaneous refinements of finite markings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRationalCurves
open DeligneLineBetti DeligneKummer DeligneNormalization DeligneNormalizedLine
open Schemes CategoryTheory
open scoped AffineRings Schemes
variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    {I : Ideal R} {J : Ideal S}

theorem finite_model (A : Model I) : (locus I).Finite := by
  let E := chart A
  rw [← E.onto.image_preimage (locus I)]
  apply Set.Finite.image
  have h : E.image ⁻¹' locus I=MarkedLine.marks A.poles.a A.marks.b :=
    Set.ext fun x => (cut_iff I _).trans (A.support x)
  rw [h,← (distinct A.marks).range]
  exact finite_range _

theorem grows (A : Model I) {K : Ideal R} (h : locus I⊆locus K) (p : (locus K).Finite) :
    ∃B:Model K,chart B=chart A := by
  let E := chart A
  have e (x : E.line) : E.image x∈locus I ↔ x∈MarkedLine.marks A.poles.a A.marks.b :=
    (cut_iff I _).trans (A.support x)
  have d : Covers E.f K := fun x hx => (cut_iff K x).mp (h ((cut_iff I x).mpr (A.covers hx)))
  apply E.make d
  · have j : InjOn E.image (E.image ⁻¹' (locus K \ locus I)) := by
      intro x hx y _ he
      have u := off A.f I A.birational.inj A.covers (E.image x) hx.2
      apply (homeomorph A.poles).injective
      exact u.unique (spec_comp _ _).symm ((spec_comp _ _).symm.trans he.symm)
    have t := p.sdiff.preimage j
    have a : (MarkedLine.marks A.poles.a A.marks.b).Finite := (distinct A.marks).range ▸ finite_range _
    exact (a.union t).subset (fun x hx =>
      (em (E.image x∈locus I)).elim (fun z => Or.inl ((e x).mp z)) (fun z => Or.inr ⟨hx,z⟩))
  let x := (distinct A.marks).mark 0
  exact ⟨x,h ((e x).mpr ((distinct A.marks).member 0))⟩

theorem locus_meet (I K : Ideal R) : locus (I⊓K)=locus I∪locus K := by
  ext x
  obtain ⟨z,rfl⟩ := (affineHomeo R).surjective x
  change specMap z∈locus (I⊓K) ↔ specMap z∈locus I ∨ specMap z∈locus K
  simp only [locus,cut_iff]
  constructor
  · intro p
    by_cases e : z∈AffineRings.V I
    · exact .inl e
    right
    obtain ⟨a,ha,hn⟩ := Set.not_subset.mp e
    intro b hb
    change z b=0
    have r : z (a*b)=0 := p ⟨I.mul_mem_right _ ha,K.mul_mem_left _ hb⟩
    rw [map_mul] at r
    exact (mul_eq_zero.mp r).resolve_left hn
  exact fun e => e.elim (fun d _ h => d h.1) (fun d _ h => d h.2)

theorem singleton (x : Character R) : locus (RingHom.ker x)={specMap x} := by
  ext y
  obtain ⟨z,rfl⟩ := (affineHomeo R).surjective y
  change specMap z∈locus _ ↔ specMap z=specMap x
  rw [locus,cut_iff,spec_inj.eq_iff]
  refine ⟨fun h => AlgHom.ext fun r => ?_,fun e => by rw [e];exact (le_refl (RingHom.ker x))⟩
  have p : z (r-algebraMap ℂ R (x r))=0 := h (by change x (_-_)=0;simp)
  rw [map_sub,z.commutes] at p
  exact sub_eq_zero.mp p

theorem none : locus (⊤:Ideal R)=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨z,rfl⟩ := (affineHomeo R).surjective x
  have e : z 1=0 := (cut_iff _ z).mp hx (show (1:R)∈(⊤:Ideal R) from trivial)
  rw [map_one] at e;exact one_ne_zero e

theorem closed {V : Set (Points R)} (h : V.Finite) : ∃I:Ideal R,locus I=V := by
  induction V,h using Set.Finite.induction_on with
  | empty => exact ⟨⊤,none⟩
  | @insert x _ _ _ ih =>
    obtain ⟨z,rfl⟩ := (affineHomeo R).surjective x
    obtain ⟨I,rfl⟩ := ih
    exact ⟨RingHom.ker z ⊓ I,by rw [locus_meet,singleton,singleton_union];rfl⟩

theorem enlarge (E : Chart R) {V : Set (Points R)} (h : V.Finite) :
    ∃ (I : Ideal R) (A : Model I),chart A=E ∧ V⊆locus I := by
  obtain ⟨I,A,rfl⟩ := E.anchor
  obtain ⟨K,e⟩ := closed ((finite_model A).union h)
  obtain ⟨B,g⟩ := grows A (K:=K) (by rw [e];exact subset_union_left)
    (by rw [e];exact (finite_model A).union h)
  exact ⟨K,B,g,by rw [e];exact subset_union_right⟩

end SharpPeriods.DeligneRationalCurves
