module

public import PeriodCurveComparisons.Finite

@[expose] public section

/-!
# A unique mixed structure determined by actual maps of marked schemes
-/

noncomputable section

namespace SharpPeriods.CurveComparisons

open Set Function CategoryTheory AlgebraicGeometry
open Schemes (Space Point along)
open DeligneMarked (Mark arrow)
open DeligneClosedSupports (Algebraic)
open DeligneCurveDimension (Small curves)
open DeligneExceptional (pair)
open DeligneGeometry (Mixed)
open RelativeBetti (pull)
open SaitoExact (RationalMap)
open MixedProducts (Generates Separates)
open DeligneEffective (Effective)
open DeligneGradedPolarization (All)
open scoped Schemes Classical Topology
set_option autoImplicit false

variable {k : ℕ} {S : Theory k} {A B : Site} {Z : A.Data k} {Y : B.Data k}
theorem compose (f : From S A) (g : To S A) : (S.mixed f.1).Maps (S.mixed g.1) ((g.2.betti k).comp (f.2.betti k)) := by
  rw [←Site.Map.comp_eq]
  exact S.maps (A:=g.1) (B:=f.1) (g.2.comp f.2)

theorem from_sources (h : Spanned S A) (t : Receives S A Z) :
    (∀X,Receives S A X → X=Z) ∧ Effective Z ∧ All Z ∧ Sends S A Z := by
  obtain ⟨n,f,u⟩ := h.finite
  let F := fun i => (f i).2.betti k
  have s (i) := t (f i)
  have b := MixedProducts.descent F s u (fun i => S.effective (f i).1) (fun i => S.graded (f i).1)
  exact ⟨fun X w => MixedProducts.push_unique F u s X (fun i => w (f i)),b.1,b.2,fun g =>
    (MixedProducts.arrow F u s _ (g.2.rational k)).mpr (fun i => compose (f i) g)⟩

theorem from_tests (h : Detected S A) (t : Sends S A Z) :
    (∀X,Sends S A X → X=Z) ∧ Effective Z ∧ All Z ∧ Receives S A Z := by
  obtain ⟨n,f,u⟩ := h.finite
  let F := fun i => (f i).2.betti k
  have s (i) := t (f i)
  have b := MixedProducts.effective F s u (fun i => S.effective (f i).1)
  have c := MixedProducts.polarized F s u (fun i => S.effective (f i).1) (fun i => S.graded (f i).1)
  exact ⟨fun X w => MixedProducts.pull_unique F u s X (fun i => w (f i)),b,c,fun g =>
    (MixedProducts.checks F u s _ (g.2.rational k)).mpr (fun i => compose g (f i))⟩

theorem canonical (h : Enclosed S A) : ∃! Z,Agrees S A Z := by
  obtain ⟨_,f,p⟩ := h.1.finite
  obtain ⟨_,g,q⟩ := h.2.finite
  obtain ⟨Z,⟨s,w⟩,_⟩ := MixedProducts.present (fun i => (f i).2.betti k) (fun j => (g j).2.betti k) (A.closed.full k)
    (fun i => (f i).2.rational k) (fun j => (g j).2.rational k) p q (fun i j => compose (f i) (g j))
  have a : Receives S A Z := fun t => (MixedProducts.checks _ q w _ (t.2.rational k)).mpr (fun j => compose t (g j))
  have b := from_sources h.1 a
  exact ⟨Z,⟨a,b.2.2.2⟩,fun _ e => b.1 _ e.1⟩

def mixed (h : Enclosed S A) : A.Data k := (canonical h).choose
theorem agrees (h : Enclosed S A) : Agrees S A (mixed h) := (canonical h).choose_spec.1

theorem agrees_known (a : A∈S.objects) (h : Enclosed S A) : mixed h=S.mixed ⟨A,a⟩ :=
  (canonical h).unique (agrees h) (respects S A a)


end SharpPeriods.CurveComparisons
