module

public import PeriodRelativePotential.Forms
public import PeriodPureCharts

@[expose] public section

/-!
# Local holomorphic increments in intrinsic coordinates on a smooth variety
-/

noncomputable section

namespace SharpPeriods.RelativePotential

open Set Function Filter CategoryTheory AlgebraicGeometry
open AlgebraicBundleSheet AlgebraicBundleLine Schemes
open PureCup PureDisk Cycles.Chains
open scoped Topology Classical AffineRings Schemes
set_option autoImplicit false
variable {X Y : Space} {R J : Type} [CommRing R] [Algebra ℂ R] [Fintype J]
  (D : Sheet ℂ R J) (a : affine R ⟶ X)
open AlgebraicBundle (Op)
open PureCharts (cm)
open DeligneCech (points)
open PureLocal (pull)
variable (f : Raw (points X) 1)


def Primitive (x : Pt R) := ∃ g:Vec J → ℂ,AnalyticAt ℂ g (coords D x) ∧
  ∃ U∈𝓝 x,Pulls (pull (cm a) f) (g ∘ coords D) U

def Analytic := ∀ x : Point X,∃ U : X.left.Opens,origin x∈U ∧
  ∀ V:Op X,V.val≤U → ∀ (J : Type) [Fintype J] (D : Sheet ℂ (Op.ring V) J) (y : Character (Op.ring V)),
    Primitive D (Op.chart V).enter f y

variable {m : ℕ} {U : Cover X m} {b : Y ⟶ X} {M : Set (Point X)} (T : Regions U b)
  (p : X ⟶ affine ℂ) (e : range (along b)=M)
open AlgebraicBundleCech (diagram)
local notation "Π₀" => diagram T p
local notation "Γ₀" => DeligneCech.atlas T p e

theorem discrete_map (i : Cech.Index m) (k : affine R ⟶ affine (T i).ring) :
    liftMap Π₀ Γ₀ i (algebraMapOf k)=cm (k ≫ (T i).into) := by
  apply ContinuousMap.ext
  intro x
  change specMap (x.comp (algebraMapOf k)) ≫ (T i).into=specMap x ≫ k ≫ (T i).into
  rw [spec_comp,spec_recover,Category.assoc]

theorem analytic {d : (diagram T p).absolute.Z} (q : Local Π₀ Γ₀ d f) : Analytic f := by
  intro x
  obtain ⟨i,hi,u,rfl⟩ := PureReality.lift Γ₀ x
  have g : ¬Schemes.relative i := by obtain ⟨j,rfl⟩ := PureReality.initial hi;simp [Schemes.relative,eq_comm]
  let O := U.sectionAt (names i)
  have v : origin (applyAt (T i).into u)∈O := ((T i).image.subset (mem_range_self u)).1
  refine ⟨O,v,fun V hV K _ F y => ?_⟩
  have s : range (Op.chart V).enter.left⊆O := (Schemes.Chart.support_open_eq _ _).subset.trans hV
  obtain ⟨k,t⟩ := (T i).universal _ (Op.chart V).enter s (fun r => (g r).elim)
  have m' := q i hi (algebraMapOf k) F y
  rw [discrete_map,t] at m'
  obtain ⟨l,A,hA,b',v'⟩ := m'
  exact ⟨l,(b' _ (mem_of_mem_nhds hA)).1,A,hA,v'⟩


end SharpPeriods.RelativePotential
