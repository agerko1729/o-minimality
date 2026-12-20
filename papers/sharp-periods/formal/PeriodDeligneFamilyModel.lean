module

public import PeriodDeligneArrows

@[expose] public section

/-! # A finite modification of a family with enlarged marking -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFamilyModel
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap DeligneArrows
open DeligneFamilies (PureAt)
open DeligneExceptional (Model)
open DeligneTerms (Pure)
variable (A B:Family K)

structure Presentation where
  Z : Space
  j : Z⟶A.X
  [closed : IsClosedImmersion j.left]
  larger : marks A⊆range (along j)
  finite : ∀x:K→ₐ[ℂ]ℂ,((replace A j).mark x).Finite
  u : Map B (replace A j)
  [small : IsFinite u.f.left]
  equal : u.equal
  unique : u.unique
attribute [instance] Presentation.closed Presentation.small

variable {A B}
namespace Presentation
variable (T:Presentation A B)
abbrev J := replace A T.j
abbrev insert := enlarge A T.j T.larger

variable [PureAt B.p B.i] (x:K→ₐ[ℂ]ℂ)
def model : Model (A.top x) where
  Y:= B.top x
  f:= T.u.point x
  small:= inferInstanceAs (IsFinite (T.u.fiber (specMap x)).left)
  E:= T.J.mark x
  fin:=T.finite x
  outside:=T.u.outside x T.unique
def large : (T.model x).Large (A.mark x) :=
  ⟨_,T.finite x,inside A T.j T.larger x,Subset.rfl⟩

variable [IsSeparated A.p.left]
instance separated : IsSeparated (A.top x).hom :=
  inferInstanceAs (IsSeparated (Limits.pullback.snd A.p.left (specMap x).left))
instance finiteType : LocallyOfFiniteType (A.top x).hom :=
  RelativeBetti.IntegralChains.of_closed (inclusion A.p (specMap x))
instance compact : CompactSpace (A.top x).left :=
  RelativeBetti.IntegralChains.compact (inclusion A.p (specMap x))

def middle (k:ℕ) : T.J.MixedAt k := fun x => (T.large x).totalSpace k
def mixed (k:ℕ) : A.MixedAt k := fun x => (T.large x).result k
omit [Algebra.FiniteType ℂ K]
omit [IsSeparated A.p.left] in
theorem bigger (k:ℕ) : field k T.insert.arrow x=(T.large x).push k :=
  congrArg (RelativeBetti.pull k) (enlarged A T.j T.larger x)
theorem projects (k:ℕ) : Maps k T.insert.arrow (T.middle k) (T.mixed k) := by
  intro y
  rw [T.bigger]
  exact (T.large y).projects k
theorem onto {k:ℕ} (h:0<k) : Surjective (field k T.insert.arrow x) := by
  rw [T.bigger]
  exact DeligneExceptional.onto (T.large x).total (T.large x).larger h
end Presentation

end SharpPeriods.DeligneFamilyModel


end

/-! ## Comparison with the pure source on every fiber -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFamilyModel
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap DeligneArrows
open DeligneFamilies (PureAt)
open DeligneExceptional (Model)
open DeligneTerms (Pure)
variable (A B:Family K)

theorem source {X:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    {M:DeligneMarked.Mark X} {C:Model X} (U:C.Large M) {N:DeligneMarked.Mark C.Y}
    (e:N=DeligneExceptional.pre C.f U.B) (n:N.Finite) (a:MapsTo (along C.f) N U.B) (k:ℕ) :
    Bijective (RelativeBetti.pull k (DeligneMarked.arrow C.f a)) ∧
    (U.totalSpace k).Maps (DeligneMarked.mixed n k) (RelativeBetti.pull k (DeligneMarked.arrow C.f a)) := by
  subst N
  exact ⟨U.bijective k,U.maps k⟩

variable {A B}
namespace Presentation
variable (T:Presentation A B) [PureAt B.p B.i] [IsSeparated A.p.left]
omit [Algebra.FiniteType ℂ K]
theorem fiber (x:K→ₐ[ℂ]ℂ) (k:ℕ) :
    Bijective (field k T.u.arrow x) ∧ (T.middle k x).Maps (B.fibered k x) (field k T.u.arrow x) := by
  let q := T.u.marking x T.equal
  have b : (B.mark x).Finite := q.symm ▸ (DeligneExceptional.preimage (T.u.point x) (T.finite x))
  have c := source (T.large x) (N:=B.mark x) q b (T.u.mapped (specMap x)) k
  have s : B.fibered k x=DeligneMarked.mixed b k := (DelignePureAbsolute.identifies _ b k).symm
  erw [s,field,Map.computes]
  exact c

theorem natural (k:ℕ) : Maps k T.u.arrow (T.middle k) (B.fibered k) := fun x => (T.fiber x k).2
end Presentation

end SharpPeriods.DeligneFamilyModel


end

/-! ## Descent from the smooth model to the original marked pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFamilyModel
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap DeligneArrows
open DeligneFamilies (PureAt)
open DeligneExceptional (Model)
open DeligneTerms (Pure)
variable (A B:Family K)

variable {A B}
namespace Presentation
variable (T:Presentation A B) [PureAt B.p B.i] [IsSeparated A.p.left]
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (g:affine L⟶affine K) (h:A.supports (range g.left)) (v:B.supports (range g.left))
    (q:T.J.supports (range g.left))
include q in
theorem transfer {k:ℕ} (e:0<k) {a d l} (s:Result g B k v (B.fibered k) a d l) :
    Result g A k h (T.mixed k) a d l := by
  have b := sub g v q k T.u.arrow (T.natural k) (fun x => (T.fiber x k).1.1) s
  exact quotient g h q k T.insert.arrow (T.projects k) (fun x => T.onto x e) b

variable {C:Family K} [PureAt C.p C.i] (U:Presentation A C)
omit [Algebra.FiniteType ℂ K] in
theorem independent (r:∀x,∃z:C.top x⟶B.top x,z≫T.u.point x=U.u.point x) (k:ℕ) : T.mixed k=U.mixed k := by
  funext x
  obtain ⟨z,hz⟩ := r x
  exact DeligneExceptionalMaps.independent (T.large x) (U.large x) z hz k
end Presentation

structure Claims : Prop where
  comparison : ∀{K:Type} [CommRing K] [Algebra ℂ K] {A B:Family K} (T:Presentation A B)
    [PureAt B.p B.i] [IsSeparated A.p.left] (k:ℕ), Maps k T.u.arrow (T.middle k) (B.fibered k) ∧
    Maps k T.insert.arrow (T.middle k) (T.mixed k) ∧
    ∀x,Bijective (field k T.u.arrow x) ∧ (0<k → Surjective (field k T.insert.arrow x))
  transfer : ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] {A B:Family K} (T:Presentation A B)
    [PureAt B.p B.i] [IsSeparated A.p.left]
    {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (g:affine L⟶affine K) (h:A.supports (range g.left)) (v:B.supports (range g.left)),
    T.J.supports (range g.left) → ∀k,0<k → ∀a d l,Result g B k v (B.fibered k) a d l →
      Result g A k h (T.mixed k) a d l
theorem verified : Claims where
  comparison T _ _ k := ⟨T.natural k,T.projects k,fun x => ⟨(T.fiber x k).1,T.onto x⟩⟩
  transfer T _ _ _ _ _ _ _ g h v r _ e _ _ _ s := T.transfer g h v r e s

end SharpPeriods.DeligneFamilyModel
