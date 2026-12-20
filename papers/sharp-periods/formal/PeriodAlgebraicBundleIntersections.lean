module

public import PeriodAlgebraicBundleClosed
public import PeriodAlgebraicBundleReduced

@[expose] public section

/-! # Smooth reduced closed intersections over a scheme -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleIntersections
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Topology Schemes AlgebraicGeometry
variable {X Y Z : Scheme.{0}} (p : X ⟶ Y)
/-- A smooth relative reduced closed subscheme on the indicated support. -/
def Piece (V : Set X) : Prop :=
  ∃(T:Scheme) (j:T⟶X),AlgebraicGeometry.IsReduced T ∧ IsClosedImmersion j ∧ Set.range j=V ∧ Smooth (j ≫ p)
/-- Finite Mayer–Vietoris construction using smooth reduced supports. -/
inductive Parts : Set X → Prop
  | leaf {V} : Piece p V → Parts V
  | union {V W} : Parts V → Parts W → Parts (V ∩ W) → Parts (V ∪ W)

abbrev Whole := Parts p Set.univ
variable {p} {V : Set X}
theorem Parts.closed (h : Parts p V) : IsClosed V := by
  induction h with
  | leaf t =>
    obtain ⟨T,j,_,hj,rfl,_⟩ := t
    have := hj
    exact (IsClosedImmersion.isClosedEmbedding j).isClosed_range
  | union _ _ _ a b _ => exact a.union b
theorem reduced (h : AlgebraicBundleReduced.SmoothReduction p) : Whole p := by
  obtain ⟨T,j,a,b,c,d⟩ := h
  exact .leaf ⟨T,j,a,b,Set.range_eq_univ.mpr c.1,d⟩
theorem Piece.apply (h : Piece p V) (i : Z ⟶ X) [IsClosedImmersion i] [AlgebraicGeometry.IsReduced Z]
    (hi : Set.range i=V) : Smooth (i ≫ p) := by
  obtain ⟨T,j,hT,hj,he,hu⟩ := h
  have := hT
  have := hj
  have := hu
  have : AlgebraicGeometry.Surjective (pullback.fst i j) := ⟨Set.range_eq_univ.mp (by
    rw [Scheme.Pullback.range_fst,he,← hi,preimage_range])⟩
  have : AlgebraicGeometry.Surjective (pullback.snd i j) := ⟨Set.range_eq_univ.mp (by
    rw [Scheme.Pullback.range_snd,hi,← he,preimage_range])⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.fst i j)
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd i j)
  have e : i ≫ p = inv (pullback.fst i j) ≫ pullback.snd i j ≫ j ≫ p := by
    rw [← pullback.condition_assoc,IsIso.inv_hom_id_assoc]
  rw [e]
  infer_instance

end SharpPeriods.AlgebraicBundleIntersections


end

/-! ## Restriction of smooth closed pieces to open subschemes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleIntersections
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Topology Schemes AlgebraicGeometry
variable {X Y Z : Scheme.{0}} (p : X ⟶ Y)
variable {p} {V : Set X}
theorem Parts.restrict (h : Parts p V) (i : Z ⟶ X) [IsOpenImmersion i] : Parts (i ≫ p) (i ⁻¹' V) := by
  induction h with
  | leaf t =>
    obtain ⟨T,j,hT,hj,rfl,hu⟩ := t
    have := hT
    have := hj
    have := hu
    refine .leaf ⟨pullback j i,pullback.snd j i,isReduced_of_isOpenImmersion (pullback.fst j i),
      inferInstance,Scheme.Pullback.range_snd j i,?_⟩
    rw [← pullback.condition_assoc]
    infer_instance
  | union _ _ _ a b c => exact .union a b c
theorem Parts.cancel (i : Y ⟶ Z) [IsOpenImmersion i] (h : Parts (p ≫ i) V) : Parts p V := by
  induction h with
  | leaf t =>
    obtain ⟨T,j,hT,hj,he,hu⟩ := t
    refine .leaf ⟨T,j,hT,hj,he,?_⟩
    let v := j ≫ p
    have : Smooth (v ≫ i) := by rw [show v ≫ i = j ≫ p ≫ i from Category.assoc ..];exact hu
    let e := IsOpenImmersion.isPullback_lift_id (v ≫ i) i (by rintro _ ⟨x,rfl⟩;exact ⟨v x,rfl⟩)
    have ht : e.isoPullback.hom ≫ pullback.fst i (v ≫ i) = v := by
      apply (cancel_mono i).mp
      rw [Category.assoc,pullback.condition,← Category.assoc,e.isoPullback_hom_snd,Category.id_comp]
    change Smooth v
    rw [← ht]
    infer_instance
  | union _ _ _ a b c => exact .union a b c
theorem Whole.base (h : Whole p) (i : Z ⟶ Y) [IsOpenImmersion i] :
    Whole (pullback.snd p i) := by
  apply Parts.cancel i
  rw [← pullback.condition]
  exact h.restrict (pullback.fst p i)

end SharpPeriods.AlgebraicBundleIntersections


end

/-! ## The ideal of a closed union in an affine chart -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleIntersections

open CategoryTheory AlgebraicGeometry PrimeSpectrum
open scoped Topology Schemes AlgebraicGeometry
variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R]
abbrev projection (K R : Type) [CommRing K] [CommRing R] [Algebra K R] := Spec.map (CommRingCat.ofHom (algebraMap K R))
theorem smooth (I : Ideal R) (h : Piece (projection K R) (zeroLocus (I : Set R))) :
    Algebra.Smooth K (R ⧸ I.radical) := by
  let J := I.radical
  let v := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  have : IsClosedImmersion v := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : _root_.IsReduced (R ⧸ J) := (Ideal.isRadical_iff_quotient_reduced J).mp (Ideal.radical_isRadical _)
  have hv : Set.range v=zeroLocus (I:Set R) := by
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk J))=_
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker,zeroLocus_radical]
  have e := h.apply v hv
  dsimp only [v,projection] at e
  rw [← Spec.map_comp] at e
  exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P:=@Smooth)
    (φ:=CommRingCat.ofHom (algebraMap K (R ⧸ J)))).mp e)
theorem algebra {V : Set (Spec (CommRingCat.of R))} (h : Parts (projection K R) V) :
    ∀ I : Ideal R,zeroLocus (I:Set R)=V → AlgebraicBundleUnion.Pieces K I := by
  induction h with
  | leaf h =>
    intro I e
    exact AlgebraicBundleUnion.reduced (smooth I (e.symm ▸ h))
  | @union X Y hx hy _ a b c =>
    let J := vanishingIdeal (R:=R) X
    let L := vanishingIdeal (R:=R) Y
    have hj : zeroLocus (J:Set R)=X := (zeroLocus_vanishingIdeal_eq_closure _).trans hx.closed.closure_eq
    have hl : zeroLocus (L:Set R)=Y := (zeroLocus_vanishingIdeal_eq_closure _).trans hy.closed.closure_eq
    intro I hi
    have he : zeroLocus (I:Set R)=zeroLocus ((J⊓L:Ideal R):Set R) := by rw [zeroLocus_inf,hj,hl,hi];rfl
    have e := congrArg vanishingIdeal he
    rw [vanishingIdeal_zeroLocus_eq_radical,vanishingIdeal_zeroLocus_eq_radical] at e
    exact .same e (.union (a _ hj) (b _ hl) (c _ (by rw [zeroLocus_sup,hj,hl];rfl)))
theorem ring (h : Whole (projection K R)) : AlgebraicBundleUnion.Pieces K (⊥:Ideal R) :=
  algebra h ⊥ zeroLocus_bot

end SharpPeriods.AlgebraicBundleIntersections


end

/-! ## Ordinary finite closed covers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleIntersections
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Topology Schemes AlgebraicGeometry
variable {X Y Z : Scheme.{0}} (p : X ⟶ Y)
variable {ι : Type} (f : ι→Set X)
theorem distribute (s : Finset ι) (U : Set X) :
    U ∩ s.sup f = s.sup (fun j => U ⊓ f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s _ ih => rw [Finset.sup_insert,Finset.sup_insert,← ih];exact inter_union_distrib_left _ _ _
theorem assemble (s : Finset ι) (h : s.Nonempty) (hs : ∀u⊆s,u.Nonempty → Parts p (u.inf f)) :
    Parts p (s.sup f) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp at h
  | insert a s ha ih =>
    have he : Parts p (f a) := by simpa using hs {a} (by simp) (by simp)
    by_cases hn : s.Nonempty
    · rw [Finset.sup_insert]
      refine .union he (ih f hn fun u hu => hs u (hu.trans (Finset.subset_insert _ _))) ?_
      rw [distribute]
      apply ih _ hn
      intro u hu hv
      have eq : u.inf (fun j => f a ⊓ f j)=(insert a u).inf f := by
        rw [Finset.inf_insert]
        refine le_antisymm (le_inf ?_ ?_) (Finset.le_inf fun i hi => inf_le_inf_left _ (Finset.inf_le hi))
        · obtain ⟨b,hb⟩ := hv
          exact (Finset.inf_le (f:=fun j => f a ⊓ f j) hb).trans inf_le_left
        exact Finset.le_inf fun j hj => (Finset.inf_le (f:=fun j => f a ⊓ f j) hj).trans inf_le_right
      rw [eq]
      exact hs _ (Finset.insert_subset_insert _ hu) (by simp)
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simpa using he
theorem cover (s : Finset ι) (h : s.Nonempty) (hc : s.sup f=univ)
    (hs : ∀u⊆s,u.Nonempty → Piece p (u.inf f)) : Whole p :=
  show Parts p univ from hc ▸ assemble p f s h (fun u hu he => .leaf (hs u hu he))

end SharpPeriods.AlgebraicBundleIntersections


end

/-! ## Supports of the regions of the scheme pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleIntersections

open CategoryTheory AlgebraicGeometry
open scoped Topology Schemes AlgebraicGeometry
open Schemes
open AlgebraicBundleSmooth (opened)
abbrev Support {K : Type} [CommRing K] {m : ℕ} (A : AlgebraicPairs.Covering m K) :=
  ∀i,AlgebraicBundleUnion.Pieces K (A.ideal i)
variable {X Y Z : Schemes.Space}
theorem through (p : X ⟶ Z) (i : Y ⟶ X) [Mono i.left] (hp : Whole p.left) (hi : Whole (i ≫ p).left)
    {W : X.left.Opens} {r : Prop} (A : Region i W r) : Whole (A.into ≫ p).left := by
  by_cases h : r
  · obtain ⟨v,hv⟩ := A.factors h
    have he : v.left ≫ i.left = A.into.left := congrArg Over.Hom.left hv
    have : Mono v.left := mono_of_mono_fac he
    have : IsOpenImmersion v.left := opened (W := i.left ⁻¹ᵁ W) v (by
      rintro _ ⟨x,rfl⟩
      change (v.left ≫ i.left) x ∈ W
      rw [he];exact A.inside (mem_range_self x)) (by
        intro T g hg
        obtain ⟨j,hj⟩ := A.universal T (g ≫ i) (by rintro _ ⟨x,rfl⟩;exact hg (mem_range_self x)) (fun _ => ⟨g,rfl⟩)
        refine ⟨j,Over.OverMorphism.ext ?_⟩
        apply (cancel_mono i.left).mp
        change (j.left ≫ v.left) ≫ i.left = _
        rw [Category.assoc,he];exact congrArg Over.Hom.left hj)
    rw [← hv,Category.assoc]
    exact hi.restrict v.left
  have : IsOpenImmersion A.into.left := opened A.into A.inside fun T g hg =>
    A.universal T g hg fun a => (h a).elim
  exact hp.restrict A.into.left

theorem region {K : Type} [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K) (i : Y ⟶ X)
    [Mono i.left] (hp : Whole p.left) (hi : Whole (i ≫ p).left) {m} {C : Cover X m} (A : Regions C i)
    : Support (A.covering p) := by
  intro j
  let f := (A j).into ≫ p
  have h : Whole (specMap (algebraMapOf f)).left := by rw [spec_recover];exact through p i hp hi (A j)

  exact ring (K:=K) (R:=(A.covering p).ring j) h


end SharpPeriods.AlgebraicBundleIntersections


end

/-! ## The whole-chart de Rham comparison for closed unions -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleIntersections

open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech AlgebraicBundleBase
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
open AlgebraicBundle GeometricDiagram AlgebraicBundleClasses
open AlgebraicBundleSmooth (data coordinates computes)
variable {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    (D : GeometricPeriods.Image P) (C : Chart D.M) [Nontrivial C.ring]
    (A : LocalPeriods.Atlas P.p P.i (AlgebraicBundleClasses.test D C)) (hD : RegularSingular D.F)
attribute [local instance] AlgebraicBundleSmooth.modules
open AlgebraicBundleCovariant
def Good := Support (data D C A)
theorem chart (h : Good D C A) : Bijective (sections D C A hD) := by
  let T := data D C A
  let Q := Embeddings.generators T
  let V := model D C A hD
  have he := AlgebraicBundleSmooth.models P (terms A) (layout A) (Op.chart C.U).enter
    (paths A (stable P)) (patch A) P.degree
  exact C.frame.equivFun.symm.bijective.comp (AlgebraicBundleClosed.comparison Q (plain _ _) (coordinates D C)
    V (AlgebraicBundleEnvelope.covered Q h) he)

include hD in
theorem comparison (h : Good D C A) : ∃!e : A.Classes P.degree ≃ₗ[C.ring] C.sections,
    AlgebraicBundleCovariant.Identifies D C A e.toLinearMap := by
  let v := LinearEquiv.ofBijective (sections D C A hD) (chart D C A hD h)
  refine ⟨v,⟨period D C A hD,covariant D C A hD,differential D C A hD,split D C A hD⟩,fun e he => ?_⟩
  apply LinearEquiv.ext
  exact fun w => AlgebraicBundleSmooth.separates D C A w (he.1 w) (AlgebraicBundleCovariant.period D C A hD w)


end SharpPeriods.AlgebraicBundleIntersections


end

/-! ## The comparison isomorphism of algebraic D-modules -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleIntersections

open CategoryTheory AlgebraicGeometry LocalPeriods LocalPeriods.LocalClass AlgebraicBundle
open scoped Topology Schemes AlgebraicGeometry AffineArithmetic
open AlgebraicBundleSheaf (IsoClaim)
variable {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
  (D : GeometricPeriods.Image P) (hr : RegularSingular D.F)
variable (hp : Whole P.p.left) (hi : Whole (P.i ≫ P.p).left)

include hp hi in
theorem intersections (C : AlgebraicBundle.Chart D.M) [Nontrivial C.ring]
    (A : Atlas P.p P.i (AlgebraicBundleClasses.test D C)) : Good D C A := by
  let U := AlgebraicBundleClasses.test D C
  have : IsOpenImmersion U.enter.left := inferInstanceAs (IsOpenImmersion (Op.chart C.U).enter.left)
  have hh : Whole (U.mark P.p P.i ≫ U.projection P.p).left := by
    rw [Schemes.pullMap_snd]
    exact hi.base U.enter.left
  exact region _ _ (hp.base U.enter.left) hh A.regions

variable [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left]
attribute [local instance] AlgebraicBundleIntrinsic.compact
include hr hp hi in
theorem isomorphism : IsoClaim D := by
  apply AlgebraicBundleReduced.isomorphism D hr
  intro W x hx
  obtain ⟨T,hT,hW⟩ := AlgebraicBundle.shrink D.M W x hx
  have hI : Nontrivial T.ring := AlgebraicBundleClasses.nonempty D T hT
  obtain ⟨B⟩ := exists_atlas P.p P.i (AlgebraicBundleClasses.test D T)
  exact ⟨T,hI,hT,hW,B,chart D T B hr (intersections D hp hi T B)⟩

structure Claims : Prop where
  cover : ∀ {X Y : Scheme} (p : X⟶Y) {ι : Type} (f : ι→Set X) (s : Finset ι),
    s.Nonempty → s.sup f=univ → (∀u⊆s,u.Nonempty → Piece p (u.inf f)) → Whole p
  comparison : ∀ {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left],Whole P.p.left → Whole (P.i ≫ P.p).left →
      (∀ d : ℤ,IsoClaim (GeometricGlobal.image P d)) ∧
      ∀D : GeometricPeriods.Image P, RegularSingular D.F → IsoClaim D

theorem verified : Claims where
  cover := @cover
  comparison := by
    intro S _ P _ _ hp hi
    exact ⟨fun d => isomorphism _ (GeometricGlobal.regular _ d) hp hi,fun D h => isomorphism D h hp hi⟩

end SharpPeriods.AlgebraicBundleIntersections
