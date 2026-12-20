module

public import PeriodIntrinsicFibers.Inverse
public import PeriodSaitoDescent

@[expose] public section

/-!
# Canonical structures on the fibers commute with base change
-/

noncomputable section

namespace SharpPeriods.IntrinsicFibers

open Set Function CategoryTheory AlgebraicGeometry
open GeometricPeriods (Pair)
open Schemes (Space along Point)
open DeligneTerms (Pure)
open DeligneMarked (Mark arrow mixed)
open DeligneStrata (Structure Variation)
open DeligneGeometry (Mixed)
open Cycles.Transport (pair pair_ext ofHomeomorph)
open RelativeBetti (pull lattice)
open scoped Schemes Classical Topology
set_option autoImplicit false
variable {S T X Y Z : Space} {A : Mark X} {B : Mark Y} {k : ℕ}

open DeligneRelativeCup (marks)
variable [Smooth S.hom] (P : Pair S)

def System (N : Structure P) := ∀ x, Canonical (X:=Schemes.fiber P.p x) (A:=marks P x) (k:=P.degree) (N x)
def Has := ∀ x, Nonempty (Chart (X:=Schemes.fiber P.p x) (marks P x))

theorem existence (b : Has P) : ∃! M : Structure P, System P M :=
  ⟨fun x => ((b x).some).result P.degree,fun x => ⟨(b x).some,rfl⟩,
    fun _ s => funext fun x => (unique (b x)).unique (s x) ⟨(b x).some,rfl⟩⟩

variable [Smooth T.hom] (g : T ⟶ S) [LocallyOfFiniteType (Schemes.pull P.p g).hom]
  [CompactSpace (Schemes.pull P.p g).left] (h : MixedInverseImage.Stable P g)
local notation "Q" => MixedInverseImage.change P g h
local notation "C" => MixedInverseImage.matching P g h

theorem change (b : Has P) : Has Q :=
  fun x => ⟨shift (Schemes.Canonical.iso P.p g x) (Schemes.Canonical.relative P.p P.i g x) (b _).some⟩

theorem compatible {M : Structure P} {N : Structure Q} (m : System P M) (n : System Q N) :
    SaitoDescent.Maps C M N := by
  intro x
  let e := Schemes.Canonical.iso P.p g x
  have s := Schemes.Canonical.relative P.p P.i g x
  have t := identifies e s (n x) (m (along g x))
  have r : (MixedInverseImage.base C x).symm.toLinearMap =
      pull P.degree (Schemes.Canonical.comparison P.p P.i g x).hom := by
    ext a b
    exact congrArg a (Schemes.Canonical.rebase_eq P.p P.i g x P.degree b)
  rw [r]
  exact t


end SharpPeriods.IntrinsicFibers
