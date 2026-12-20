module

public import PeriodPureEuler
public import PeriodPureBott.Connecting

@[expose] public section

/-! # The acyclic middle term of the exterior Euler sequence. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureBott
open Koszul
open PureEuler PureTwists PureBott.Diagram
variable {ι : Type} [LinearOrder ι] [Fintype ι] {S T U' : Face ι} (n : ℕ)

abbrev V (n : ℕ) (S : Face ι) := ↥((W ι).localPiece (-n) S.val)
abbrev Y (n : ℕ) (S : Face ι) := ↥(ambient S n)
abbrev Z (n : ℕ) (S : Face ι) := R S n

abbrev addV (S : Face ι) : AddCommGroup (V n S) := inferInstance
abbrev modV (S : Face ι) : Module ℂ (V n S) := inferInstance
abbrev addY (S : Face ι) : AddCommGroup (Y n S) := inferInstance
abbrev modY (S : Face ι) : Module ℂ (Y n S) := inferInstance
abbrev addZ (S : Face ι) : AddCommGroup (Z n S) := inferInstance
abbrev omegaModule (R : Type) [CommRing R] [Algebra ℂ R] (n : ℕ) :
    Module ℂ (DeRham.Omega ℂ R n) := inferInstance
abbrev modZ (S : Face ι) : Module ℂ (Z n S) := omegaModule (U S) n
attribute [local instance] addV modV addY modY addZ modZ

def frame (S : Face ι) : Y n S ≃ₗ[ℂ] (Term ι n → V n S) :=
  (coordinates S n).trans (LinearEquiv.piCongrRight fun _ => (read S (-n)).symm)

def coeff (t : Term ι n) (S : Face ι) : Y n S →ₗ[ℂ] V n S :=
  (LinearMap.proj t).comp (frame n S).toLinearMap

theorem read_coeff (t : Term ι n) (S : Face ι) (x : Y n S) :
    (read S (-n) (coeff n t S x)).val = (basis S n).repr x.val t :=
  congrArg Subtype.val ((read S (-n)).apply_symm_apply (coordinates S n x t))

theorem natural (t : Term ι n) (h : S ≤ T) (x : Y n S) :
    coeff n t T (onH h n x) = (W ι).res (-n) h (coeff n t S x) := by
  apply (read T (-n)).injective
  apply Subtype.ext
  rw [read_coeff,PureTwists.restrict,read_coeff]
  exact repr_pass h n x.val t

def twists : Diagram (index ι) (V n) where
  map h := (W ι).res (-n) h
  comp h g x := (W ι).res_comp (-n) h g x

def middle : Diagram (index ι) (Y n) where
  map h := onH h n
  comp {i j k} h g x := by
    apply (frame n k).injective
    funext t
    let b : i≤j := h
    let c : j≤k := g
    change coeff n t k (onH c n (onH b n x)) = coeff n t k (onH (b.trans c) n x)
    rw [natural,natural,natural]
    exact (W ι).res_comp (-n) h g _

def forms : Diagram (index ι) (Z n) where
  map {i j} h := onR (S:=i) (T:=j) h n
  comp {i j k} h g x := by
    let b : i≤j := h
    let c : j≤k := g
    have e : (res (S:=j) (T:=k) c).comp (res (S:=i) (T:=j) b) = res (S:=i) (T:=k) (b.trans c) := AlgHom.ext fun _ => Proj.res_comp ..
    change DeRham.pull (res (S:=j) (T:=k) c) n (DeRham.pull (res (S:=i) (T:=j) b) n x) = _
    rw [←DeRham.pull_comp,e]
    rfl

theorem coeff_d (t : Term ι n) (x : Space (Y (ι:=ι) n)) :
    line (coeff n t) ((middle (ι:=ι) n).d x) = (W ι).cech (-n) (line (coeff n t) x) :=
  (middle (ι:=ι) n).commute (twists n) _ (fun h => natural n t h) x

theorem acyclic (h : 0<n) (hn : n<Fintype.card ι) : (middle (ι:=ι) n).Acyclic := by
  intro x hx
  have ex (t : Term ι n) : ∃ y,(W ι).cech (-n) y = line (coeff n t) x :=
    vanishes _ _ (fun _ => by omega) (fun _ => by omega) _ (by rw [←coeff_d,hx,map_zero])
  choose y hy using ex
  let v : Space (Y (ι:=ι) n) := fun j => (frame n j).symm (fun t => y t j)
  have e (t) : line (coeff n t) v = y t := funext fun j =>
    congrFun ((frame n j).apply_symm_apply _) t
  refine ⟨v,funext fun j => (frame n j).injective (funext fun t => ?_)⟩
  exact congrFun ((coeff_d n t v).trans ((congrArg _ (e t)).trans (hy t))) j
end SharpPeriods.PureBott
