module

public import PeriodRelativePotential.Correction

@[expose] public section

/-!
# The Čech scalar correction is zero along the whole marked locus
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

theorem glue (v:(PureReality.complex S E).E) (h:∀i,((PureReality.complex S E).d v) i 0=0) :
    ∃p:Y→ℂ,∀i,Cech.level i=0 → ∀x,p (T.map i x)=PureReality.node S E v i x  := by
  have test (r:ℂ) : PureReality.Compatible (PureReality.node S E (r • v))  := by
    intro t x
    rw [←PureReality.point,map_smul]
    change (r*((PureReality.complex S E).d v) t 0 _).im=0
    rw [h,Pi.zero_apply,mul_zero,Complex.zero_im]
  choose i hi a ha using PureReality.lift T
  refine ⟨fun x => PureReality.node S E v (i x) (a x),fun j hj x => ?_⟩
  have e (r:ℂ) : (r*PureReality.node S E v (i _) (a (T.map j x))).im=(r*PureReality.node S E v j x).im  :=
    PureReality.agrees T _ (test r) (hi _) hj _ _ (ha _)
  exact Complex.ext (by simpa using e Complex.I) (by simpa using e 1)


open DeligneMarkedFaces (raise Plain Edge)
open Cech (level coefficient)
theorem marked (v : (PureReality.complex S E).E) (h : ∀ i,((PureReality.complex S E).d v) i 0=0)
    (p : Y → ℂ) (q : ∀ i,level i=0 → ∀ x,p (T.map i x)=PureReality.node S E v i x) :
    ∀ y∈M,p y=0 := by
  intro y hy
  obtain ⟨j,hj,e⟩ := PureReality.lift T y
  have u : Plain j := by obtain ⟨a,rfl⟩ := PureReality.initial hj;simp [Plain,eq_comm]
  have b : y∈range (T.map (raise j)) := by
    rw [T.image] at e ⊢
    intro k hk
    rw [DeligneMarkedFaces.up,Finset.mem_insert] at hk
    rcases hk with rfl|t
    · exact hy
    exact e k t
  obtain ⟨x,rfl⟩ := b
  let g := fun i (a : Edge i (raise j)) => PureReality.node S E v i (S.space.map i (raise j) a x)
  have t := PureReality.point S E v (raise j) x
  change ((PureReality.complex S E).d v) (raise j) 0 _=∑ i,∑ a,coefficient i (raise j) • g i a at t
  rw [h,Pi.zero_apply,DeligneMarkedFaces.incidence u] at t
  have r : (∑ i,∑ a:Edge i j,coefficient i j • g (raise i) (DeligneMarkedFaces.upperEdge u a))=0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun a _ => by have o := (Cech.adj a).order;omega
  rw [r,sub_zero] at t
  have m := DFunLike.congr_fun (T.comm j _ (DeligneMarkedFaces.boundary u)) x
  rw [←m]
  exact (q j hj _).trans t.symm


end SharpPeriods.RelativePotential
