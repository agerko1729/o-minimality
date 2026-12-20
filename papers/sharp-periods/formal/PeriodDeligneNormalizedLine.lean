module

public import PeriodDeligneNormalizedLine.Basic

@[expose] public section

/-! # Lifting arbitrary algebraic maps of pairs to the rational charts -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNormalizedLine
open DeligneLineBetti DeligneKummer DeligneNormalization RelativeBetti Schemes CategoryTheory
open scoped AffineRings Schemes
variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    {I : Ideal R} {J : Ideal S}

abbrev Valid (p : R →ₐ[ℂ] S) (J : Ideal S) (I : Ideal R) :=
  MapsTo (along (specMap p)) (DeligneModification.mark (cut J)) (DeligneModification.mark (cut I))

theorem valid (p : R →ₐ[ℂ] S) (h : I≤J.comap p) : Valid p J I := by
  intro x hx
  obtain ⟨u,rfl⟩ := (affineHomeo S).surjective x
  have e := (cut_iff J u).mp hx
  change specMap u ≫ specMap p∈DeligneModification.mark (cut I)
  rw [← spec_comp,cut_iff]
  exact fun _ r => e (h r)

def map (p : R →ₐ[ℂ] S) (h : Valid p J I) : pair J ⟶ pair I :=
  DeligneExcision.move (DeligneModification.map (specMap p)) h

namespace Model
variable (A : Model I) (B : Model J) (p : R →ₐ[ℂ] S) (h : Valid p J I)

include h in
theorem lifts : ∃(u:A.poles.Ring →ₐ[ℂ] B.poles.Ring) (g:B.T ⟶ A.T),
    DeligneLineHodge.Geometric A.marks B.marks g u ∧ g ≫ A.arrow=B.arrow ≫ map p h := by
  let _ := domain B.poles
  let _ := normal B.poles
  obtain ⟨u,hu⟩ := A.lift (B.f.comp p)
  let v : C(B.L,A.L) :=
    ⟨fun x => (homeomorph A.poles).symm (along (specMap u) (homeomorph B.poles x)),
      (homeomorph A.poles).symm.continuous.comp ((continuous_along _).comp (homeomorph B.poles).continuous)⟩
  have e (x : B.L) : atPoint A.poles (v x)=(atPoint B.poles x).comp u := by
    apply spec_inj
    rw [spec_comp]
    exact (homeomorph A.poles).apply_symm_apply _
  have l (x : B.L) : A.arrow.hom.right (v x)=along (specMap p) (B.arrow.hom.right x) := by
    rw [eval,eval,e,AlgHom.comp_assoc,hu,← AlgHom.comp_assoc,spec_comp]
    rfl
  have t : MapsTo v (MarkedLine.marks B.poles.a B.marks.b) (MarkedLine.marks A.poles.a A.marks.b) := by
    intro x hx
    apply (A.support _).mp
    rw [← cut_iff,← eval,l,eval]
    exact h ((cut_iff J _).mpr ((B.support x).mpr hx))
  refine ⟨u,DeligneExcision.move v t,e,?_⟩
  apply Cycles.Transport.pair_ext;ext x
  exact l x
end Model

end SharpPeriods.DeligneNormalizedLine


end

/-! ## Strict functoriality and independence of rational normalization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNormalizedLine
open DeligneLineBetti DeligneKummer DeligneNormalization RelativeBetti Schemes CategoryTheory
open scoped AffineRings Schemes
variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    {I : Ideal R} {J : Ideal S}

theorem compose {T U V : TopPair.{0}} (g : T ⟶ U) (h : U ⟶ V) (k : ℕ) :
    RelativeBetti.pull k (g ≫ h)=(RelativeBetti.pull k g).comp (RelativeBetti.pull k h) := by
  unfold RelativeBetti.pull;rw [Functor.map_comp];rfl

theorem same (p : R →ₐ[ℂ] R) (e : p=AlgHom.id ℂ R) (h : Valid p I I) :
    map p h = 𝟙 _ := by
  apply Cycles.Transport.pair_ext;ext x
  change x ≫ specMap p=x
  rw [e,spec_id];exact Category.comp_id (show Schemes.Point (affine R) from x)

namespace Model
variable (A : Model I) (B : Model J)

theorem natural (p : R →ₐ[ℂ] S) (h : Valid p J I) :
    A.mixed.Maps B.mixed (RelativeBetti.pull 1 (map p h)) := by
  obtain ⟨u,g,hg,e⟩ := A.lifts B p h
  have b := DeligneTransport.comp _ A.maps (DeligneLineHodge.natural _ _ g u hg)
  rw [← compose,e,compose] at b
  exact DeligneTransport.lift (B.compare 1) B.mixed.full
    (RationalHodge.agrees_fractions _ (DeligneExcision.exact_lattice B.arrow 1 (B.integral 1))) _ b

theorem independent (C : Model I) : A.mixed=C.mixed := by
  have h : Valid (AlgHom.id ℂ R) I I := valid _ le_rfl
  have d := A.natural C _ h
  rw [same _ rfl,RelativeBetti.pull,(Cycles.Transport.singular 1).map_id] at d
  exact DeligneGeometry.Mixed.independent d.weight d.hodge

end Model

def canonical (e : Nonempty (Model I)) : DeligneGeometry.Mixed (lattice (pair I) 1) :=
  (Classical.choice e).mixed

theorem computed (A : Model I) (e : Nonempty (Model I)) : A.mixed=canonical e := A.independent _

end SharpPeriods.DeligneNormalizedLine


end

/-! ## Comparison and uniqueness on affine schemes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNormalizedLine
open DeligneLineBetti DeligneKummer DeligneNormalization RelativeBetti Schemes CategoryTheory
open scoped AffineRings Schemes
variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    {I : Ideal R} {J : Ideal S}

structure Claims : Prop where
  comparison : ∀ {R : Type} [CommRing R] [Algebra ℂ R] {I : Ideal R} (A : Model I),
    (∀k,IsIso ((RelativeBetti.integral k).map A.arrow)) ∧
    DeligneTate.graded A.mixed ∧
    (∀ (E : (DeligneLine.D A.marks).Presentation) (x : Cohomology (pair I) 1),
      x∈A.mixed.F 1 ↔ ∃z,DeligneLineLog.logarithmic A.poles z ∧
        perfect A.marks E 1 (DeligneLine.classOf A.marks (z,0))=RelativeBetti.pull 1 A.arrow x) ∧
    (RationalHodge.Rational (lattice (pair I) 1) (A.mixed.F 1) ↔ ∀ (j : Fin A.m) (i : Fin A.n),
      DeligneLineExtension.Torsion ((A.marks.b j.succ-A.poles.a i)/(A.marks.b 0-A.poles.a i)))
  independent : ∀ {R : Type} [CommRing R] [Algebra ℂ R] {I : Ideal R} (A C : Model I),
    A.mixed=C.mixed
  natural : ∀ {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    {I : Ideal R} {J : Ideal S} (A : Model I) (B : Model J) (p : R →ₐ[ℂ] S) (h : Valid p J I),
    A.mixed.Maps B.mixed (RelativeBetti.pull 1 (map p h))

theorem verified : Claims := ⟨fun A => ⟨A.integral,A.graded,A.simple,A.split⟩,@Model.independent,@Model.natural⟩

end SharpPeriods.DeligneNormalizedLine
