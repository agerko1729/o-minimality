module

public import PeriodPureGraphCurves
public import PeriodIsotrivialCurves

@[expose] public section

/-! # Canonical mixed structures of open curves under proper étale base change -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureGraphDescent
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open DeligneMarked (Mark arrow)
open DeligneRelativeCup (marks)
open DeligneStrata (Structure)
open PurePunctured (Compactification)
open PureGraphCurves (system Result)
open MixedInverseImage (Stable change matching)
open scoped Schemes
variable {S T U V:Space} {A:Mark U} {B:Mark V}

def shift (e:U≅V)(D:Compactification V):Compactification U where
  X:=D.X
  i:=e.hom ≫D.i
  openImmersion:=by rw [Over.comp_left];infer_instance
  Z:=D.Z
  image:=by
    rw [show along (e.hom≫D.i)=along D.i ∘along e.hom from funext fun x=>(Category.assoc _ _ _).symm,
      range_comp,show range (along e.hom)=univ from (Schemes.pointHomeo e).surjective.range_eq,image_univ,D.image]

structure Models [Smooth S.hom] (P:Pair S) where
  model :∀s,Compactification (Schemes.fiber P.p s)
  finite:∀s,(marks P s).Finite

variable [Smooth S.hom] {P:Pair S}
abbrev Models.M (D:Models P):=system P D.model D.finite

theorem unique (D E:Models P):D.M=E.M:=funext fun s=>PureGraphCurves.canonical P _ _ s _ _

def Good (P:Pair S)(i:ℕ)(l:ℕ):=∃D:Models P,DeligneSystems.Admissible D.M i l

theorem Good.get {i:ℕ} {l:ℕ}(h:Good P i l)(D:Models P):DeligneSystems.Admissible D.M i l:=by
  obtain ⟨E,r⟩:=h
  exact unique E D ▸r

abbrev width (k:ℕ):ℕ:=if k=1 then 2 else 1
abbrev Absolute (P:Pair S):=Good P P.degree (width P.degree)

theorem Absolute.all (h:Absolute P)(D:Models P):Result P D.M:=
  ⟨PureGraphCurves.canonical _ _ _,(SaitoPolarizations.reads (DeligneSubquotient.realizes (h.get D))).1,
    h.get D,fun _ _=>SaitoPolarizations.verified.boundary (h.get D)⟩

end SharpPeriods.PureGraphDescent
end

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureGraphDescent
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open DeligneMarked (Mark arrow)
open DeligneRelativeCup (marks)
open DeligneStrata (Structure)
open PurePunctured (Compactification)
open PureGraphCurves (system Result)
open MixedInverseImage (Stable change matching)
open scoped Schemes
variable {S T U V:Space} {A:Mark U} {B:Mark V}

variable [Smooth S.hom] [Smooth T.hom] (P:Pair S)(g:T⟶S) [LocallyOfFiniteType (Schemes.pull P.p g).hom]
  [CompactSpace (Schemes.pull P.p g).left] (h:Stable P g)
local notation "Q" => change P g h
local notation "C" => matching P g h

theorem compatible (D:Models P)(E:Models Q): SaitoDescent.Maps C D.M E.M:=by
  intro x
  let e:=Schemes.Canonical.iso P.p g x
  have s : MapsTo (along e.hom) (marks Q x) (marks P (along g x)):=
    fun y t=>(Schemes.Canonical.relative P.p P.i g x y).mp t
  have r:(MixedInverseImage.base C x).symm.toLinearMap =
      RelativeBetti.pull P.degree (arrow e.hom s):=by
    ext a b
    exact congrArg a (Schemes.Canonical.rebase_eq P.p P.i g x P.degree b)
  rw [r]
  exact (E.model x).functorial (E.finite x) (D.model _) (D.finite _) _ s P.degree

theorem down (E:Models Q)(f:Surjective (along g)): Nonempty (Models P):=by
  have s (x:Point S):Nonempty (Compactification (Schemes.fiber P.p x)) ∧(marks P x).Finite:=by
    obtain ⟨y,rfl⟩:=f x
    let e:=Schemes.Canonical.iso P.p g y
    refine ⟨⟨shift e.symm (E.model y)⟩,((E.finite y).image (along e.hom)).subset ?_⟩
    intro z u
    obtain ⟨w,rfl⟩:=(Schemes.pointHomeo e).surjective z
    exact ⟨w,(Schemes.Canonical.relative P.p P.i g y w).mpr u,rfl⟩
  exact ⟨⟨fun x=>(s x).1.some,fun x=>(s x).2⟩⟩

theorem trace [IsProper g.left][Etale g.left](v:Function.Surjective g.left)
    (f:Function.Surjective (along g)){i l:ℕ}(t:Good Q i l):Good P i l:=by
  obtain ⟨E,b⟩:=t
  obtain ⟨D⟩:=down P g h E f
  exact ⟨D,(compatible P g h D E).trace v (MixedInverseImage.canonical P g h 0 0).1.rational b⟩

end SharpPeriods.PureGraphDescent
