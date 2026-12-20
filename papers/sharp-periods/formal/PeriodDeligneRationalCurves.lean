module

public import PeriodDeligneRationalCurves.Source
public import PeriodDeligneFiniteMarks
public import PeriodDelignePinchedCurves

@[expose] public section

/-! # Quotients of mixed Tate structures by classes of weight zero -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRationalCurves
open RationalHodge DeligneGeometry
variable {V X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {L : Set V} {K : Set X} (f : V →ₗ[ℂ] X)

theorem rational (e : MapsTo f L K) {W : Submodule ℂ V} (h : Rational L W) :
    Rational K (W.map f) := by
  have t : Submodule.span ℂ (W.subtype '' within L W)=W := by
    rw [← Submodule.map_span,h,Submodule.map_top,Submodule.range_subtype]
  rw [← t,Submodule.map_span]
  apply DeligneTate.generated
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact e hx

theorem complementary {A B : Submodule ℂ V} (s : Surjective f) (p : IsCompl A B)
    (h : f.ker≤A) : IsCompl (A.map f) (B.map f) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have t : y-x∈A := h (by change f (y-x)=0;rw [map_sub,eq,sub_self])
    have u : y∈A := (sub_add_cancel y x) ▸ A.add_mem t hx
    rw [← eq,Submodule.disjoint_def.mp p.disjoint y u hy,map_zero]
  apply codisjoint_iff.mpr
  rw [← Submodule.map_sup,p.sup_eq_top,Submodule.map_top,LinearMap.range_eq_top.mpr s]

variable (M : Mixed L) (t : DeligneTate.graded M) (k : Hodge.Full K)
  (e : MapsTo f L K) (s : Surjective f) (h : f.ker≤M.W 0) (a : M.F 0=⊤)

include t k e s h a in
theorem inherited : DeligneTate.Tate (fun i => (M.W i).map f) (fun i => (M.F i).map f) K := by
  have r := (DeligneTate.iff_tate _).mp t
  refine ⟨k,fun i => rational f e (M.rational _),fun _ _ b => Submodule.map_mono (M.up b),
    fun _ _ b => Submodule.map_mono (M.down b),?_,fun i => congrArg _ (r.even i),fun p => ?_⟩
  · obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := M.bounds
    exact ⟨⟨i,by rw [hi,Submodule.map_bot]⟩,
      ⟨j,by rw [hj,Submodule.map_top,LinearMap.range_eq_top.mpr s]⟩⟩
  by_cases hp : 0<p
  · exact complementary f s (r.compl p) (h.trans (M.up (by omega)))
  exact (complementary f s (r.compl p).symm
    (le_top.trans (a.ge.trans (M.down (by omega))))).symm

def quotient : Mixed K := (inherited f M t k e s h a).mixed

theorem projects : M.Maps (quotient f M t k e s h a) f :=
  ⟨fun _ b => integral _ (e b),fun _ x hx => ⟨x,hx,rfl⟩,fun _ x hx => ⟨x,hx,rfl⟩⟩

end SharpPeriods.DeligneRationalCurves


end

/-! ## The weight-zero kernel of removing auxiliary marks -/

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
open RelativeBetti DeligneGeometry
variable {V : Set (Points R)} {U : Set (Points S)}

abbrev Z (V : Set (Points R)) := lattice (DeligneExcision.pair V) 1

structure Large (V : Set (Points R)) where
  I : Ideal R
  A : Model I
  sub : V⊆locus I

theorem exists_large (E : Chart R) (t : V.Finite) : Nonempty (Large V) := by
  obtain ⟨I,A,_,s⟩ := enlarge E t
  exact ⟨⟨I,A,s⟩⟩

namespace Large
variable (T : Large V)

include T in
theorem finite : V.Finite := (finite_model T.A).subset T.sub

include T in
theorem full : Hodge.Full (Z V) := by
  let _ := T.A.poles.smooth
  let _ := finiteType _ T.A.birational
  let _ := affine_type R
  obtain ⟨J,rfl⟩ := closed T.finite
  let _ := cut_closed J
  have _ := IntegralChains.finite_closed (cut J) 1
  exact RelativeBetti.full _ _

abbrev arrow := DeligneFiniteMarks.arrow T.sub
def push := RelativeBetti.pull 1 T.arrow
theorem onto : Surjective T.push := by
  let _ := BaseChange.affine_t2 R
  let _ := T.finite.to_subtype
  let _ := (finite_model T.A).to_subtype
  exact DeligneFiniteMarks.surjective T.sub

theorem zero : T.A.mixed.F 0=⊤ := by
  change DeligneTransport.pull (T.A.compare 1) (DeligneTate.flag (DeligneLineHodge.F₁ (distinct T.A.marks)) 0)=_
  simp only [DeligneTate.flag,le_refl,ite_true,DeligneTransport.pull,Submodule.comap_top]

theorem kernel : T.push.ker≤T.A.mixed.W 0 := by
  rw [T.A.lowest]
  intro x hx
  change T.push x=0 at hx
  apply (DeligneLineHodge.loops (distinct T.A.marks) _).mpr
  intro p hp
  let q : PathCocycles.Arc (Points R) := PathHomology.image T.A.arrow p
  have hq : q 1=q 0 := congrArg T.A.arrow.hom.right hp
  let v := PathHomology.path (DeligneExcision.pair V) ℂ q (Or.inl hq)
  have l := PathHomology.map_path ℂ T.A.arrow p (Or.inl hp)
  have m := PathHomology.map_path ℂ T.arrow q (Or.inl hq)
  change x (PathHomology.push ℂ T.A.arrow _)=0
  refine (congrArg x l).trans ((congrArg x m).symm.trans ?_)
  change T.push x v=0
  rw [hx];rfl

theorem map_integral : MapsTo T.push (Z (locus T.I)) (Z V) :=
  fun _ h => RelativeBetti.integral_pull _ _ h

theorem tate : DeligneTate.Tate (fun i => (T.A.mixed.W i).map T.push)
    (fun i => (T.A.mixed.F i).map T.push) (Z V) := inherited T.push T.A.mixed T.A.graded T.full T.map_integral T.onto T.kernel T.zero

def mixed : Mixed (Z V) := T.tate.mixed

theorem maps : T.A.mixed.Maps T.mixed T.push :=
  projects T.push T.A.mixed T.A.graded T.full T.map_integral T.onto T.kernel T.zero

theorem graded : DeligneTate.graded T.mixed := ⟨T.tate.even,T.tate.grade⟩
end Large

end SharpPeriods.DeligneRationalCurves


end

/-! ## Strict naturality by simultaneous enlargement of the markings -/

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
open RelativeBetti DeligneGeometry
variable {V : Set (Points R)} {U : Set (Points S)}

abbrev Valid (p : R →ₐ[ℂ] S) (U : Set (Points S)) (V : Set (Points R)) :=
  MapsTo (along (specMap p)) U V
abbrev move (p : R →ₐ[ℂ] S) (h : Valid p U V) :=
  DeligneExcision.move (DeligneModification.map (specMap p)) h

theorem identity (p : R →ₐ[ℂ] R) (e : p=AlgHom.id ℂ R) (h : Valid p V V) :
    move p h = 𝟙 _ := by
  apply Cycles.Transport.pair_ext;ext x
  change x ≫ specMap p=x
  rw [e,spec_id];exact Category.comp_id (show Points R from x)

theorem id_valid (V W : Set (Points R)) (h : V⊆W) : Valid (AlgHom.id ℂ R) V W := by
  intro x hx;rw [along,spec_id,Category.comp_id];exact h hx

namespace Large
variable (T : Large V) (P : Large U)

theorem aligned (p : R →ₐ[ℂ] S) (h : Valid p U V) (d : Valid p (locus P.I) (locus T.I)) :
    T.mixed.Maps P.mixed (RelativeBetti.pull 1 (move p h)) := by
  have l := DeligneTransport.comp _ (T.A.natural P.A p d) P.maps
  have g : P.arrow ≫ DeligneNormalizedLine.map p d=move p h ≫ T.arrow := by
    apply Cycles.Transport.pair_ext;ext;rfl
  have e : P.push.comp (RelativeBetti.pull 1 (DeligneNormalizedLine.map p d)) =
      (RelativeBetti.pull 1 (move p h)).comp T.push := by
    unfold push;rw [← compose,← compose,g]
  rw [e] at l
  refine ⟨fun _ hx => RationalHodge.integral _ (RelativeBetti.integral_pull _ _ hx),?_,?_⟩
  · rintro j _ ⟨x,hx,rfl⟩;exact l.weight j hx
  rintro j _ ⟨x,hx,rfl⟩;exact l.hodge j hx

theorem refines (A : Large V) (h : locus A.I⊆locus T.I) : T.mixed=A.mixed := by
  have l := T.aligned A _ (id_valid V V Subset.rfl) (id_valid _ _ h)
  rw [identity _ rfl,RelativeBetti.pull,(Cycles.Transport.singular 1).map_id] at l
  exact Mixed.independent l.weight l.hodge

theorem natural (p : R →ₐ[ℂ] S) (h : Valid p U V) :
    T.mixed.Maps P.mixed (RelativeBetti.pull 1 (move p h)) := by
  let Q := along (specMap p) '' locus P.I
  have hq : Q.Finite := (finite_model P.A).image _
  obtain ⟨I,A,_,u⟩ := enlarge (chart T.A) ((finite_model T.A).union hq)
  let C : Large V := ⟨I,A,T.sub.trans (subset_union_left.trans u)⟩
  rw [← C.refines T (subset_union_left.trans u)]
  exact C.aligned P p h (fun x hx => u (Or.inr ⟨x,hx,rfl⟩))

theorem independent (A : Large V) : T.mixed=A.mixed := by
  have l := T.natural A _ (id_valid V V Subset.rfl)
  rw [identity _ rfl,RelativeBetti.pull,(Cycles.Transport.singular 1).map_id] at l
  exact Mixed.independent l.weight l.hodge

end Large

end SharpPeriods.DeligneRationalCurves


end

/-! ## Intrinsic mixed Hodge structure of a rational affine curve -/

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
open RelativeBetti DeligneGeometry
variable {V : Set (Points R)} {U : Set (Points S)}

def intrinsic (E : Chart R) (h : V.Finite) : Mixed (Z V) :=
  (Classical.choice (exists_large E h)).mixed

theorem computed (E : Chart R) (h : V.Finite) (T : Large V) : intrinsic E h=T.mixed :=
  Large.independent _ _

theorem independent (E F : Chart R) (h : V.Finite) : intrinsic E h=intrinsic F h :=
  Large.independent _ _

theorem graded (E : Chart R) (h : V.Finite) : DeligneTate.graded (intrinsic E h) := Large.graded _

theorem polarized (E : Chart R) (h : V.Finite) (k : ℕ) :
    Nonempty (PureDegeneration.Polarized ((intrinsic E h).gr_full (2*(k:ℤ))) (2*k)
      ((intrinsic E h).grF (2*(k:ℤ)))) :=
  PureDegeneration.diagonal_polarized _ _ k ((graded E h).2 k)

theorem natural (E : Chart R) (F : Chart S) (h : V.Finite) (t : U.Finite) (p : R →ₐ[ℂ] S)
    (e : Valid p U V) : (intrinsic E h).Maps (intrinsic F t) (RelativeBetti.pull 1 (move p e)) :=
  Large.natural _ _ p e

theorem formula (E : Chart R) (h : V.Finite) (T : Large V) (i : ℤ) :
    (intrinsic E h).F i=(T.A.mixed.F i).map T.push ∧
    (intrinsic E h).W i=(T.A.mixed.W i).map T.push := by
  rw [computed E h T];exact ⟨rfl,rfl⟩

theorem agrees (E : Chart R) (A : Model I) : intrinsic E (finite_model A)=A.mixed := by
  let T : Large (locus I) := ⟨_,A,Subset.rfl⟩
  have e : T.arrow=𝟙 _ := by apply Cycles.Transport.pair_ext;ext;rfl
  have h := T.maps
  rw [Large.push,e,RelativeBetti.pull,(Cycles.Transport.singular 1).map_id] at h
  exact (computed E _ T).trans (Mixed.independent h.weight h.hodge).symm

theorem absolute (E : Chart R) (A : Model I) (e : (locus I).Subsingleton) :
    RationalHodge.Rational (Z (∅ : Set (Points R))) ((intrinsic E finite_empty).F 1) ↔
      RationalHodge.Rational (Z (locus I)) (A.mixed.F 1) := by
  let T : Large (∅ : Set (Points R)) := ⟨I,A,empty_subset _⟩
  rw [computed E _ T]
  have g := DeligneFiniteMarks.one T.sub e
  let f := DeligneExcision.dual T.arrow 1 g
  have h : DeligneTransport.pull f (T.mixed.F 1)=A.mixed.F 1 :=
    (DeligneTransport.reflects T.push f.injective T.maps 1).2
  rw [← h]
  exact (DeligneTransport.both f (RationalHodge.agrees_fractions _
    (DeligneExcision.exact_lattice T.arrow 1 g)) _).symm

end SharpPeriods.DeligneRationalCurves


end

/-! ## A nonsplit weight extension in absolute H¹ of a singular curve -/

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
open RelativeBetti DeligneGeometry
variable {V : Set (Points R)} {U : Set (Points S)}

open DelignePinchedCurves (Ring two glued)
def exampleChart : Chart Ring := chart glued
abbrev empty : Set (Points Ring) := ∅

theorem singular : ¬Algebra.FormallySmooth ℂ Ring ∧
    ¬ RationalHodge.Rational (Z empty) ((intrinsic exampleChart (V:=empty) finite_empty).F 1) := by
  refine ⟨DelignePinchedCurves.bad,fun q => DelignePinchedCurves.mixed
    ((absolute exampleChart glued ?_).mp q)⟩
  let a : Character Ring := DelignePinchedCurves.char two (fun _ => ()) 0
  have e : DelignePinchedCurves.ideal two Ring=RingHom.ker a := by
    ext x
    change two.eval x.val=0 ↔ two.eval x.val 0=0
    refine ⟨fun g => congrFun g 0,fun g => funext fun i => ?_⟩
    exact ((DelignePinchedCurves.mem _ _ _).mp x.prop i 0 rfl).trans g
  rw [e,singleton];exact Set.subsingleton_singleton

structure Claims : Prop where
  existence : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (E : Chart R) {V : Set (Points R)}
    (h : V.Finite),Nonempty (Large V) ∧ DeligneTate.graded (intrinsic E h) ∧
      ∀(T : Large V) i,(intrinsic E h).F i=(T.A.mixed.F i).map T.push ∧
        (intrinsic E h).W i=(T.A.mixed.W i).map T.push
  independent : ∀ {R : Type} [CommRing R] [Algebra ℂ R] {V : Set (Points R)} (E F : Chart R)
    (h : V.Finite),intrinsic E h=intrinsic F h
  natural : ∀ {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    {V : Set (Points R)} {U : Set (Points S)} (E : Chart R) (F : Chart S) (h : V.Finite)
    (t : U.Finite) (p : R →ₐ[ℂ] S) (e : Valid p U V),
      (intrinsic E h).Maps (intrinsic F t) (RelativeBetti.pull 1 (move p e))
  nonsplit : ¬Algebra.FormallySmooth ℂ Ring ∧
    ¬ RationalHodge.Rational (Z empty) ((intrinsic exampleChart (V:=empty) finite_empty).F 1)

theorem verified : Claims := by
  refine ⟨?_,@independent,@natural,singular⟩
  intro _ _ _ E _ h
  exact ⟨exists_large E h,graded E h,formula E h⟩

end SharpPeriods.DeligneRationalCurves
