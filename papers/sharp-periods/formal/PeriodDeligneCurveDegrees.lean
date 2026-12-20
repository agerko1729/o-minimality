module

public import PeriodDeligneRationalExistence

@[expose] public section

/-! # Vanishing in degrees above one -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveDegrees
open DeligneLineBetti DeligneKummer DeligneNormalization DeligneNormalizedLine
open Schemes CategoryTheory
open scoped AffineRings Schemes
variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    {I : Ideal R} {J : Ideal S}
open RelativeBetti DeligneGeometry DeligneRationalCurves
variable {V : Set (Points R)} {U : Set (Points S)}

abbrev pair (V : Set (Points R)) := DeligneExcision.pair V
abbrev H (V : Set (Points R)) (k : ℕ) := Cohomology (pair V) k
abbrev lattice (V : Set (Points R)) (k : ℕ) := RelativeBetti.lattice (pair V) k

theorem full [Algebra.FiniteType ℂ R] (I : Ideal R) (k : ℕ) :
    Hodge.Full (lattice (locus I) k) := by
  let _ := affine_type R
  let _ := cut_closed I
  have _ := IntegralChains.finite_closed (cut I) k
  exact RelativeBetti.full _ _

theorem larger (M : Model I) {k : ℕ} (h : k≠1) (x : H (locus I) k) : x=0 := by
  apply (M.compare k).injective
  exact (DeligneLineBetti.other M.marks h _).trans (map_zero _).symm

theorem higher (A : Large V) (j : ℕ) (x : H V (j+2)) : x=0 := by
  let _ := BaseChange.affine_t2 R
  let _ := A.finite.to_subtype
  let _ := (finite_model A.A).to_subtype
  let e := DeligneExcision.dual A.arrow (j+2) (DeligneFiniteMarks.iso A.sub j)
  obtain ⟨y,rfl⟩ := e.surjective x
  exact (congrArg e (larger A.A (by omega) y)).trans e.map_zero

theorem every {X : Type} [TopologicalSpace X] (k : ℕ)
    (x : Cohomology (DeligneExcision.pair (univ:Set X)) k) : x=0 := by
  let P := DeligneExcision.pair (univ:Set X)
  apply RelativeBetti.ext P k (ModuleCat.of ℂ ℂ)
  intro y
  obtain ⟨v,rfl⟩ := DeligneExcision.onto P k y
  have h : DeligneExcision.cl P k v=0 := (DeligneExcision.zero P k v).mpr ⟨0,Descent.in_all _⟩
  rw [h,map_zero];exact x.map_zero

theorem bottom : locus (⊥:Ideal R)=univ := by
  ext x
  obtain ⟨y,rfl⟩ := (affineHomeo R).surjective x
  exact iff_true_intro ((cut_iff _ y).mpr (bot_le (a:=RingHom.ker y)))

theorem void {k : ℕ} (x : H (locus (⊥:Ideal R)) k) : x=0 := by
  revert x
  rw [bottom];exact every k

theorem vanishes (B : Chart R) (I : Ideal R) (k : ℕ) (x : H (locus I) (k+2)) : x=0 := by
  by_cases e : I=⊥
  · subst I;exact void x
  exact higher (Classical.choice (exists_large B (B.finite_locus e))) _ x

end SharpPeriods.DeligneCurveDegrees


end

/-! ## The weight-zero structure on a full Betti lattice -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveDegrees
open RationalHodge DeligneGeometry
variable {V X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {L : Set V} {K : Set X} (h : Hodge.Full L)

open Deligne DeligneTate Hodge
def trivialStructure : Mixed L := mixed ⊤ ⊥ h (rational_top h) isCompl_top_bot

theorem step (i : ℤ) :
    (trivialStructure h).F i=(if i≤0 then ⊤ else ⊥) ∧
    (trivialStructure h).W i=(if i<0 then ⊥ else ⊤) := by
  change DeligneTate.flag (⊥:Submodule ℂ V) i=_ ∧ DeligneTate.weight (⊤:Submodule ℂ V) i=_
  simp only [DeligneTate.flag,DeligneTate.weight,ite_self,and_self]

theorem low : DeligneTate.graded (trivialStructure h) := by
  let A := DeligneTate.extension ⊤ ⊥ h (rational_top h) isCompl_top_bot
  exact ⟨A.even,A.grade⟩

variable (t : Hodge.Full K) (f : V →ₗ[ℂ] X) (r : MapsTo f L K)
include r in
theorem simple : (trivialStructure h).Maps (trivialStructure t) f :=
  DeligneTate.maps h _ _ t _ _ f (fun _ hx => (integral _ (r hx))) (fun _ _ => trivial) bot_le

include r in
theorem null (P : Mixed L) (Q : Mixed K) (e : ∀x,f x=0) : P.Maps Q f :=
  ⟨fun _ hx => integral _ (r hx),fun i x _ => show f x ∈ Q.W i by rw [e];exact (Q.W i).zero_mem,
    fun i x _ => show f x ∈ Q.F i by rw [e];exact (Q.F i).zero_mem⟩

end SharpPeriods.DeligneCurveDegrees


end

/-! ## All degrees, all algebraic markings and all maps of pairs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveDegrees
open DeligneLineBetti DeligneKummer DeligneNormalization DeligneNormalizedLine
open Schemes CategoryTheory
open scoped AffineRings Schemes
variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    {I : Ideal R} {J : Ideal S}
open RelativeBetti DeligneGeometry DeligneRationalCurves
variable {V : Set (Points R)} {U : Set (Points S)}

variable [Algebra.FiniteType ℂ R] (E : DeligneRationalCurves.Chart R) (I : Ideal R)

def mixed : (k : ℕ) → Mixed (lattice (locus I) k)
  | 0 => trivialStructure (full I 0)
  | 1 => if e:I=⊥ then trivialStructure (full I 1) else intrinsic E (E.finite_locus e)
  | j+2 => trivialStructure (full I (j+2))

theorem graded (k : ℕ) : DeligneTate.graded (mixed E I k) := by
  match k with
  | 0 => exact low _
  | 1 =>
    rw [mixed];split
    · exact low _
    exact DeligneRationalCurves.graded _ _
  | _+2 => exact low _

theorem independent (F : DeligneRationalCurves.Chart R) (k : ℕ) :
    mixed E I k=mixed F I k := by
  match k with
  | 0 | _+2 => rfl
  | 1 =>
    simp only [mixed]
    split
    · rfl
    exact DeligneRationalCurves.independent _ _ _

theorem first (T : Large (locus I)) (t : I≠⊥) (p : ℤ) :
    (mixed E I 1).F p=(T.A.mixed.F p).map T.push ∧
    (mixed E I 1).W p=(T.A.mixed.W p).map T.push := by
  rw [mixed,dite_eq_right t]
  exact formula _ _ _ _

variable [Algebra.FiniteType ℂ S] (F : DeligneRationalCurves.Chart S) (J : Ideal S)
  (p : R →ₐ[ℂ] S) (e : DeligneNormalizedLine.Valid p J I)

theorem natural (k : ℕ) : (mixed E I k).Maps (mixed F J k)
    (RelativeBetti.pull k (DeligneNormalizedLine.map p e)) := by
  have q (n : ℕ) : MapsTo (RelativeBetti.pull n (DeligneNormalizedLine.map p e))
      (lattice (locus I) n) (lattice (locus J) n) := fun _ h => integral_pull _ _ h
  match k with
  | 0 => exact simple _ _ _ (q 0)
  | 1 =>
    by_cases i : I=⊥
    · subst I
      exact null _ (q 1) _ _ (fun x => by rw [void x,map_zero])
    by_cases j : J=⊥
    · subst J
      exact null _ (q 1) _ _ (fun _ => void _)
    simp only [mixed,dite_eq_right i,dite_eq_right j]
    exact DeligneRationalCurves.natural E F _ _ p e
  | n+2 => exact simple _ _ _ (q _)

end SharpPeriods.DeligneCurveDegrees


end

/-! ## The fraction-field criterion in every degree -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveDegrees
open DeligneLineBetti DeligneKummer DeligneNormalization DeligneNormalizedLine
open Schemes CategoryTheory
open scoped AffineRings Schemes
variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    {I : Ideal R} {J : Ideal S}
open RelativeBetti DeligneGeometry DeligneRationalCurves
variable {V : Set (Points R)} {U : Set (Points S)}

abbrev RationalCurve (R : Type) [CommRing R] [Algebra ℂ R] :=
  Nonempty (FractionRing R ≃ₐ[ℂ] RatFunc ℂ)
variable [Algebra.FiniteType ℂ R] [IsDomain R] (r : RationalCurve R)
def select : DeligneRationalCurves.Chart R := Classical.choice (DeligneRationalExistence.criterion.mp r)
def canonical (I : Ideal R) (k : ℕ) : Mixed (lattice (locus I) k) := mixed (select r) I k
theorem comparison (I : Ideal R) (k : ℕ) :
    DeligneTate.graded (canonical r I k) ∧
    (∀ E : DeligneRationalCurves.Chart R,canonical r I k=mixed E I k) ∧
    (∀ j : ℕ,Nonempty (PureDegeneration.Polarized ((canonical r I k).gr_full (2*(j:ℤ))) (2*j)
      ((canonical r I k).grF (2*(j:ℤ))))) := by
  have h := graded (select r) I k
  exact ⟨h,fun E => independent _ _ E _,fun j => PureDegeneration.diagonal_polarized _ _ j (h.2 j)⟩
structure Claims : Prop where
  all : ∀ {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] [IsDomain R]
    (r : RationalCurve R) (I : Ideal R) (k : ℕ),
    DeligneTate.graded (canonical r I k) ∧
    (∀ E : DeligneRationalCurves.Chart R,canonical r I k=mixed E I k) ∧
    (∀ j : ℕ,Nonempty (PureDegeneration.Polarized ((canonical r I k).gr_full (2*(j:ℤ))) (2*j)
      ((canonical r I k).grF (2*(j:ℤ)))))
  vanishing : ∀ {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] [IsDomain R],
    RationalCurve R → ∀(I : Ideal R)(k : ℕ)(x : H (locus I) (k+2)),x=0
  maps : ∀ {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    [IsDomain R] [Algebra.FiniteType ℂ R] [IsDomain S] [Algebra.FiniteType ℂ S]
    (r : RationalCurve R) (I : Ideal R) (s : RationalCurve S) (J : Ideal S)
    (p : R →ₐ[ℂ] S) (e : DeligneNormalizedLine.Valid p J I) (k : ℕ),
    (canonical r I k).Maps (canonical s J k) (RelativeBetti.pull k (DeligneNormalizedLine.map p e))
theorem verified : Claims :=
  ⟨@comparison,fun r => vanishes (select r),
    fun r I s J p e k => natural (select r) I (select s) J p e k⟩

end SharpPeriods.DeligneCurveDegrees
