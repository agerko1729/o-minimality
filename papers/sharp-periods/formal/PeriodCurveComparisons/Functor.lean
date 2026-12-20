module

public import PeriodCurveComparisons.Canonical

@[expose] public section

/-!
# Strict functoriality on marked schemes beyond the initial class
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

variable (f : A.Map B)
theorem tests (a : Detected S A) (t : Sends S A Z) (u : Sends S B Y) : Y.Maps Z (f.betti k) := by
  obtain ⟨_,g,q⟩ := a.finite
  apply (MixedProducts.checks _ q (fun i => t (g i)) _ (f.rational k)).mpr
  intro i
  rw [←Site.Map.comp_eq]
  exact u ⟨(g i).1,(g i).2.comp f⟩

theorem sources (b : Spanned S B) (t : Receives S A Z) (u : Receives S B Y) : Y.Maps Z (f.betti k) := by
  obtain ⟨_,g,q⟩ := b.finite
  apply (MixedProducts.arrow _ q (fun i => u (g i)) _ (f.rational k)).mpr
  intro i
  rw [←Site.Map.comp_eq]
  exact t ⟨(g i).1,f.comp (g i).2⟩

theorem natural (a : Enclosed S A) (b : Enclosed S B) : (mixed b).Maps (mixed a) (f.betti k) :=
  tests f a.2 (agrees a).2 (agrees b).2

def extend (S : Theory k) : Theory k where
  objects := {A | Enclosed S A}
  mixed A := mixed A.prop
  effective A := (from_tests A.prop.2 (agrees A.prop).2).2.1
  graded A := (from_tests A.prop.2 (agrees A.prop).2).2.2.1
  maps f := natural f _ _

def Extends (S T : Theory k) := ∀A:S.objects,∃h:A.val∈T.objects,T.mixed ⟨A.val,h⟩=S.mixed A

theorem extends_initial (S : Theory k) : Extends S (extend S) :=
  fun A => ⟨known _ _ A.prop,agrees_known A.prop (known S _ A.prop)⟩

theorem compared {T : Theory k} (t : Extends S T) (a : A∈T.objects) : Agrees S A (T.mixed ⟨A,a⟩) := by
  constructor
  · intro g
    obtain ⟨b,h⟩ := t g.1
    rw [←h]
    exact T.maps (A:=⟨A,a⟩) (B:=⟨_,b⟩) g.2
  intro g
  obtain ⟨b,h⟩ := t g.1
  rw [←h]
  exact T.maps (A:=⟨_,b⟩) (B:=⟨A,a⟩) g.2

theorem identifies {T : Theory k} (t : Extends S T) (a : A∈T.objects) (b : Enclosed S A) :
    T.mixed ⟨A,a⟩=mixed b := (canonical b).unique (compared t a) (agrees b)


end SharpPeriods.CurveComparisons
