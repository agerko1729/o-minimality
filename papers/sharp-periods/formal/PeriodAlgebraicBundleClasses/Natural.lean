module

public import PeriodAlgebraicBundleClasses.Sections

@[expose] public section

/-! # The natural transformation on Zariski opens -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleClasses
open CategoryTheory AlgebraicGeometry Filter
open AlgebraicBundle AlgebraicBundleOrigin AlgebraicBundleSheet AlgebraicBundleDiagram
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
    (D : GeometricPeriods.Image P) (C : Chart D.M)
open LocalPeriods.LocalClass
variable [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left]
    {V W : S.left.Opens} (z : Section P.p P.i P.degree V)
def Realizes := ∀ (V : S.left.Opens) (z : Section P.p P.i P.degree V),∃! t : Γ(D.M,V),Matches D z t
namespace Realizes
variable {D} (a : Realizes D)
def apply (z : Section P.p P.i P.degree V) : Γ(D.M,V) := (a V z).choose
theorem evaluates (z : Section P.p P.i P.degree V) : Matches D z (a.apply z) := (a V z).choose_spec.1
theorem restrict (z : Section P.p P.i P.degree V) (i : W≤V) :
    a.apply (LocalPeriods.LocalClass.restrict z i) = Stalk.cut D.M i (a.apply z) := by
  apply unique _ _ (a.evaluates _)
  intro x hx b
  have h := cut D z (a.evaluates z) i x hx b
  unfold values at h ⊢
  rw [dite_eq_left hx]
  rw [dite_eq_left (i hx)] at h
  exact h

theorem transfer {E : GeometricPeriods.Image P} (c : Realizes E) {e : E.M ⟶ D.M}
    (he : GeometricComparison.Matches D E e) (z : Section P.p P.i P.degree V) :
    e.app V (c.apply z)=a.apply z :=
  unique _ _ (fun x hx b => (he _ _ _ hx b).trans (c.evaluates z x hx b)) (a.evaluates z)
end Realizes

abbrev sourceSheaf := LocalPeriods.LocalClass.sheaf P.p P.i P.degree
abbrev targetSheaf : TopCat.Sheaf (Type 1) S.left.toTopCat :=
  (sheafCompose _ ((forget AddCommGrpCat) ⋙ uliftFunctor.{1,0})).obj (RationalMorphism.sheaf D.M)

def transform (a : Realizes D) : sourceSheaf (P := P) ⟶ targetSheaf D where
  hom.app U := ↾fun z => ULift.up (a.apply (V := U.unop) z)
  hom.naturality U W f := by
    ext z
    exact congrArg ULift.up (a.restrict (V := U.unop) z (leOfHom f.unop))
end SharpPeriods.AlgebraicBundleClasses


end

/-! ## Uniqueness on all local sections and on every path -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleClasses
open CategoryTheory AlgebraicGeometry Filter
open AlgebraicBundle AlgebraicBundleOrigin AlgebraicBundleSheet AlgebraicBundleDiagram
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
    (D : GeometricPeriods.Image P) (C : Chart D.M)
open LocalPeriods.LocalClass
variable [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left]
    {V W : S.left.Opens} (z : Section P.p P.i P.degree V)
def Identifies (u : sourceSheaf (P := P) ⟶ targetSheaf D) :=
  ∀(V : S.left.Opens) (z : Section P.p P.i P.degree V),Matches D z ((u.hom.app (Opposite.op V) z).down)

theorem sheaf (a : Realizes D) : ∃! u, Identifies D u := by
  refine ⟨transform D a,fun _ z => a.evaluates z,fun u hu => ?_⟩
  apply InducedCategory.hom_ext
  ext T t
  exact congrArg ULift.up (unique D t (hu _ t) (a.evaluates t))

def functional (v : Γ(D.M,V)) : LocalPeriods.Values P.p P.i P.degree :=
  fun x => D.identify.sectionClass v x
theorem transport {T ι : Type} [TopologicalSpace T] (e : C(T,Schemes.Point S))
    (he : ∀ y,Schemes.origin (e y)∈V) (l : T → ι) (f : T → ℂ)
    {v : Γ(D.M,V)} (hv : Matches D z v) :
    LocalPeriods.Continued e l (functional D v) f ↔ LocalPeriods.Continued e l (values z) f := by
  have h (y : T) : functional D v (e y)=values z (e y) := LinearMap.ext (hv (e y) (he y))
  unfold LocalPeriods.Continued
  simp_rw [h]

end SharpPeriods.AlgebraicBundleClasses
