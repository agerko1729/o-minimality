module

public import PeriodDeligneColumns.Columns
public import PeriodAlgebraicBundleDiagram

@[expose] public section

/-! # Integration as a comparison of weight filtrations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneColumns
open Deligne DeligneComplex DeligneDiagram AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
    (S : Rings K G) (E : S.Presentation)

theorem rows {C D : Block G} {P : Partition C} {Q : Partition D} {p : C.Morphism D}
    (h : P.grade.Preserves Q.grade p.total) : respects P Q p := by
  intro i k x
  let v : C.E := Function.update 0 i x
  have he := congrFun (h k v) i
  change Q.cut i k ((p.map i).f (v i)) = (p.map i).f (P.cut i k (v i)) at he
  rw [show v i=x from Function.update_self ..] at he
  exact he

open scoped AffineRings
theorem respects.total {C D : Block G} {P : Partition C} {Q : Partition D} {p : C.Morphism D}
    (h : respects P Q p) (g : ∀i,Bijective (p.map i).h) (k : ℕ) :
    ((h.bridge g).total.total (exhaustive P) (exhaustive Q) k).toLinearMap =
      (P.preserves Q p h).map k :=
  Levels.Filtered.Quasi.eqn _ _ _ p.total h.maps.filtered (h.maps.quasi (h.quasi g))

abbrev ordinary := (AlgebraicBundleDiagram.full S.space).split S.square
abbrev test := (S.tame E).split S.square
variable [∀i,Algebra.Smooth ℂ (S.R i)]

def analytic : Bridge (columns S.abs.split) (columns (test S E)) :=
  (rows (S.preserve E)).bridge (fun i => AlgebraicBundleCompare.smooth (E i))

def restriction : Bridge (columns (ordinary S)) (columns (test S E)) :=
  (rows ((S.tame E).preserve S.square)).bridge (fun i => (AlgebraicBundleSheet.full (E i)).captures.bijective)

def integral := (analytic S E).trans (restriction S E).symm

theorem integration (k : ℕ) :
    ((integral S E).total.total (exhaustive S.abs.split) (exhaustive (ordinary S)) k).toLinearMap
    = S.graded E k := by
  let u := exhaustive S.abs.split
  let v := exhaustive (test S E)
  let w := exhaustive (ordinary S)
  let a := (analytic S E).total
  let b := (restriction S E).total
  have ha : (a.total u v k).toLinearMap = (S.preserve E).map k :=
    (rows (S.preserve E)).total (fun i => AlgebraicBundleCompare.smooth (E i)) k
  have hb : (b.total w v k).toLinearMap = ((S.tame E).preserve S.square).map k :=
    (rows ((S.tame E).preserve S.square)).total (fun i => (AlgebraicBundleSheet.full (E i)).captures.bijective) k
  change ((a.trans b.symm).total u w k).toLinearMap = S.graded E k
  rw [trans _ _ u v w k,symm b w v k]
  apply LinearMap.ext;intro x
  apply (b.total w v k).injective
  change b.total w v k ((b.total w v k).symm (a.total u v k x)) = _
  rw [LinearEquiv.apply_symm_apply]
  change (a.total u v k).toLinearMap x = (b.total w v k).toLinearMap (S.graded E k x)
  rw [ha,hb]
  exact Subtype.ext (S.determines E _).symm

end SharpPeriods.DeligneColumns


end

/-! ## The Hodge and weight filtrations under integration -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneColumns
open Deligne DeligneComplex DeligneDiagram AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
    (S : Rings K G) (E : S.Presentation)

variable (F : Filtration S.abs.grade) (k : ℕ)
def hodge (p : ℤ) := (F.on k p).map (S.pair E k)
theorem descending : Antitone (hodge S E F k) := fun _ _ h => Submodule.map_mono (F.mono k h)

abbrev betti (D : Diagram.System G) (c : D.Cancel) (r : Real G) (k : ℕ) :=
  (starSite (AlgebraicBundleDiagram.full D) c r k).transfer (Evaluation.perfect c k)

def weight (D : Diagram.System G) (c : D.Cancel) (k i : ℕ) :=
  ((columns ((AlgebraicBundleDiagram.full D).split c)).total.onWeight k i).map (Evaluation.pair c k)

def flags (r : Real G) := (betti S.space S.square r k).flags (hodge S E F k) (descending S E F k)

variable [∀i,Algebra.Smooth ℂ (S.R i)] (r : Real G)
def actual := (integral S E).pull (reality (AlgebraicBundleDiagram.full S.space) S.square r)
abbrev WdR := (columns S.abs.split).total.onWeight

theorem weight_eqn (i : ℕ) (hi : i≤depth G+1) :
    weight S.space S.square k i=(WdR S k i).map (S.pair E k) := by
  have he := (integral S E).total.total_weight (exhaustive S.abs.split) (exhaustive (ordinary S)) k i hi
  rw [integration] at he
  change ((columns (ordinary S)).total.onWeight k i).map (Evaluation.pair S.square k) = _
  rw [← he,← Submodule.map_comp];rfl

abbrev pairing := LinearEquiv.ofBijective (S.pair E k) (S.perfect E k)

theorem real_pairing :
    (Levels.conjugation (actual S E r).total (exhaustive S.abs.split) k).Real
      (betti S.space S.square r k) (S.pair E k) := by
  have he := (integral S E).total.real (exhaustive S.abs.split) (exhaustive (ordinary S)) k
    (reality (AlgebraicBundleDiagram.full S.space) S.square r).total
  rw [integration] at he
  let f := Evaluation.perfect S.square k
  have hr := (starSite (AlgebraicBundleDiagram.full S.space) S.square r k).real_transfer f
  exact fun x => (congrArg f (he x)).trans (hr _)

theorem total (F : Forms S.abs.split) (h : Purity (actual S E r) F) :
    F.total.Strict ∧ (flags S E F.total k r).Mixed (weight S.space S.square k)
      ((k:ℤ)-depth G) (depth G+1) := by
  obtain ⟨hs,hm⟩ := h.mixed k
  have t : (Levels.flags (actual S E r).total F.total (exhaustive S.abs.split) k).Identifies
      (flags S E F.total k r) (pairing S E k) :=
    identifies (real_pairing S E k r) (fun _ => rfl)
  exact ⟨hs,hm.move t (fun i hi => (weight_eqn S E k i hi).symm)⟩

end SharpPeriods.DeligneColumns


end

/-! ## Opposition and the comparison on a diagram of pure complexes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneColumns
open Deligne DeligneComplex DeligneDiagram AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
    (S : Rings K G) (E : S.Presentation)

structure Claims : Prop where
  columns : ∀ {G : Diagram.Shape} {C : Block G} {P : Partition C} {R : Reality (DeligneColumns.columns P)}
    {F : Forms P},Purity R F → ∀ k : ℕ,F.total.Strict ∧
    (Levels.flags R.total F.total (exhaustive P) k).Mixed
      ((DeligneColumns.columns P).total.onWeight k) ((k:ℤ)-depth G) (depth G+1)
  comparison : ∀ {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
    (S : Rings K G) (E : S.Presentation) [∀i,Algebra.Smooth ℂ (S.R i)] (k : ℕ),
    ((integral S E).total.total (exhaustive S.abs.split) (exhaustive (ordinary S)) k).toLinearMap
      = S.graded E k
  weights : ∀ {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
    (S : Rings K G) (E : S.Presentation) (k : ℕ) [∀i,Algebra.Smooth ℂ (S.R i)] (i : ℕ),
      i≤depth G+1 → weight S.space S.square k i=(WdR S k i).map (S.pair E k)
  result : ∀ {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
    (S : Rings K G) (E : S.Presentation) (k : ℕ) [∀i,Algebra.Smooth ℂ (S.R i)] (r : Real G)
    (F : Forms S.abs.split), Purity (actual S E r) F →
      F.total.Strict ∧ (flags S E F.total k r).Mixed (weight S.space S.square k)
        ((k:ℤ)-depth G) (depth G+1)

theorem verified : Claims where
  columns := Purity.mixed
  comparison := integration
  weights := weight_eqn
  result := total

end SharpPeriods.DeligneColumns
