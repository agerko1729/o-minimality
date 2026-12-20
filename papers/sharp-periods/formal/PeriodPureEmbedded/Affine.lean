module

public import PeriodPureEmbedded.Kernel

@[expose] public section

/-! # Coordinates on a nonempty affine chart of a projective scheme -/

noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureEmbedded
open Schemes

open Koszul SmoothProj PureProj
open PureProjective (scheme grading axes standard homogeneous generate)
attribute [local instance] MvPolynomial.gradedAlgebra
variable {m:ℕ} {B:Type} [CommRing B] [Algebra ℂ B]

abbrev enter (i:Fin m):Spec (.of (PureProjection.W (axes m) i))⟶(scheme m).left:=
  PureProj.chartMap _ _ (standard m) (basic i)

abbrev Model (q:Fin m→B):=PureProj.space (PureCone.grading q)

def frame (q:Fin m→B):Pair.Map ℂ (axes m) (PureCone.point q) where
  hom:=MvPolynomial.aeval _
  rule:=MvPolynomial.aeval_X _

def immersion (q:Fin m→B):Model q⟶scheme m:=
  map (frame q) (standard m) (PureCone.standard q) (PureCone.homogeneous q) (PureCone.onto q)

instance installed (q:Fin m→B):IsClosedImmersion (immersion q).left :=
  closed (frame q) (standard m) (PureCone.standard q) (homogeneous m) (generate m)

variable {X:Space} (f:X⟶scheme m) [IsClosedImmersion f.left] (i:Fin m)
abbrev part:=Closed.chart f.left (enter i)
abbrev Ring:=(part f i).ring
abbrev restrict:PureProjection.W (axes m) i→ₐ[ℂ]Ring f i:=(part f i).proj
abbrev inc:Spec (.of (Ring f i))⟶X.left:=(part f i).inc

def coordinates (j:Fin m):Ring f i:=restrict f i (PureProjection.x (axes m) i j)

theorem self : coordinates f i i=1:=by rw [coordinates,PureProjection.x,Proj.frac_self,map_one]

theorem onto : Surjective (PureNormalization.eval (coordinates f i)):=by
  have e:(restrict f i).comp (PureNormalization.eval (PureProjection.x (axes m) i))=
      PureNormalization.eval (coordinates f i):=MvPolynomial.comp_aeval ..
  rw [←e]
  exact Ideal.Quotient.mk_surjective.comp (PureProjection.generate _ i)

theorem nonempty [Nonempty X.left]:∃j,Nonempty (Spec (.of (Ring f j))):=by
  let z:X.left:=Classical.arbitrary _
  obtain ⟨j,y,h⟩:=(cover (standard m) (homogeneous m) (generate m)).exists_eq (f.left z)
  have v:z∈(inc f j).opensRange:=by
    rw [Closed.Chart.opens]
    exact ⟨y,h⟩
  exact ⟨j,⟨v.choose⟩⟩

theorem domain [AlgebraicGeometry.IsIntegral X.left] [Nonempty (Spec (.of (Ring f i)))]:IsDomain (Ring f i):=
  (affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion (inc f i))

end SharpPeriods.PureEmbedded
