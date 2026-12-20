module

public import PeriodRelativePotential.Mark

@[expose] public section

/-!
# Local holomorphic primitives for every first Hodge class of a closed pair
-/

noncomputable section

namespace SharpPeriods.RelativePotential

open Set Function Filter CategoryTheory
open scoped Topology Classical
open Deligne DeligneComplex DeligneDiagram DeligneColumns AlgebraicBundleDiagram
open AlgebraicBundleSheet Cycles.Chains PureCup PureDisk
open scoped AffineRings
set_option autoImplicit false
variable {m : ℕ} (S : Rings ℂ (Cech.shape m)) (E : S.Presentation)
  {Y : TopCat.{0}} {M : Set Y} {U : Cech.Cover Y m} (T : U.Atlas M S.space)

def Agrees (z:S.absolute.Z) (f:Raw Y 1) :=
  ∀i,Cech.level i=0 → ∀σ,AlgebraicBundleCompare.read (E i) univ 1 (z.val i 1) σ=f ((T.map i).comp σ.val)

theorem representative {x:DeligneRational.dual M 1} (h:x∈step S E T) :
    ∃(f:Raw Y 1) (z:S.absolute.Z),RepresentsForm f x ∧ S.abs.grade.part 1 z.val=z.val ∧
      z.val∈PureForms.forms S.abs 1 ∧ Agrees S E T z f := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨z,p,d,hz⟩:=((PureForms.filtration S.abs).mem 1 1 a).mp ha
  obtain ⟨f,v,hf,hv,e⟩ := residual S E T a z hz d
  obtain ⟨u,hu⟩ := glue S E T v hv
  have t := hf.add (increment u (marked S E T v hv u hu))
  rw [add_zero] at t
  refine ⟨_,z,t,p,d,fun i hi σ=>?_⟩
  have b := e i hi σ
  rw [PureReality.edge S E v i hi,←hu i hi,←hu i hi] at b
  exact sub_eq_iff_eq_add'.mp b

open AlgebraicBundleLine
open PureLocal (points Germ pull Integrates germ closed_pull)
def liftMap (i:Cech.Index m) {R:Type} [CommRing R] [Algebra ℂ R] (p:S.R i →ₐ[ℂ] R) :
    C(points R,Y) := (T.map i).comp (SmoothDescent.pre p)

def Local (z:S.absolute.Z) (f:Raw Y 1) :=
  ∀ (i:Cech.Index m), Cech.level i=0 →
  ∀ {R J:Type} [CommRing R] [Algebra ℂ R] [Fintype J] (p:S.R i →ₐ[ℂ] R) (D:Sheet ℂ R J) (x:Pt R),
    Germ D (pull (liftMap S T i p) f) (DeRham.pull p 1 (z.val i 1)) x

theorem local_of_agrees (z:S.absolute.Z) (f:Raw Y 1) (hf:diff f=0) (e:Agrees S E T z f) : Local S T z f := by
  intro i hi R J _ _ _ p D x
  have a : Integrates (E i) (pull (Y := points (S.R i)) (T.map i) f) (z.val i 1) := fun σ=>(e i hi σ).symm
  have d : DeRham.d ℂ R 1 (DeRham.pull p 1 (z.val i 1))=0 := by
    rw [←DeRham.pull_d,PureReality.closed S z i hi,map_zero]
  exact germ (a.pull (standard D) p) D (closed_pull (liftMap S T i p) hf) d x

def Realizes (x:DeligneRational.dual M 1) := ∃(f:Raw Y 1)(z:S.absolute.Z), RepresentsForm f x ∧ S.abs.grade.part 1 z.val=z.val ∧
  z.val∈PureForms.forms S.abs 1 ∧ Agrees S E T z f ∧ Local S T z f

theorem realizes {x:DeligneRational.dual M 1} (h:x∈step S E T) : Realizes S E T x := by
  obtain ⟨f,z,hf,a,b,c⟩ := representative S E T h
  exact ⟨f,z,hf,a,b,c,local_of_agrees S E T z f hf.absolute.closed c⟩



end SharpPeriods.RelativePotential
