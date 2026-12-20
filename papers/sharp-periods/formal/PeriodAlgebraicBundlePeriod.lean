module

public import PeriodAlgebraicBundlePeriod.Functional

@[expose] public section

/-! # Naturality at the level of the differential and singular cochain complexes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundlePeriod

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open AlgebraicBundleRelative AlgebraicBundleLimits AlgebraicBundleBase Weighted
open AlgebraicBundleTruncation (Clock Time)
open AlgebraicBundleTruncation.Diagram (send reduction)
variable {L : Type} [CommRing L] [Algebra ℂ L] {T : Rings L G} (F : T.Presentation)
    {a : K →ₐ[ℂ] L} (f : Morphism a S T) (z : Pt L)
namespace Change
theorem inside (i q) (h : q∈Inside.locus T {z} i) :
    f.point i q∈Inside.locus S {pre a z} i := by
  change S.projection i _ = _
  rw [f.projection,show T.projection i q=z from h]
abbrev topological := ((Inside.full T {z}).pull (Inside.full S {pre a z}) f.points T.square S.square
  (fun i _ _ h t => inside S f z i _ (h t))).total
abbrev tame := ((Inside.tame T F {z}).pull (Inside.tame S E {pre a z}) f.points T.square S.square
  (fun i _ _ h => ⟨fun t => inside S f z i _ (h.1 t),SmoothDescent.tame_forward (E i) (F i) (f.map i) h.2⟩)).total
abbrev singular := (Evaluation.map (T.fiber_cancel z) (S.fiber_cancel (pre a z)) (f.fiber z)).total
theorem comparison : Map.Commutes (topological S f z) (tame S E F f z)
    (Domain.test S E {pre a z}) (Domain.test T F {z}) := fun _ => rfl
theorem viewed : Map.Commutes (topological S f z) (singular S f z)
    (Inside.view (pre a z) (mem_singleton _)) (Inside.view z (mem_singleton z)) := fun _ => rfl
theorem absolute : Map.Commutes f.abs.total (tame S E F f z) (send S E {pre a z}) (send T F {z}) := by
  intro v
  funext i n σ
  let τ : AlgebraicBundleCompare.simplex (E i) (Inside.locus S {pre a z} i) n :=
    ⟨(f.point i).comp σ.val,fun t => inside S f z i _ (σ.prop.1 t),SmoothDescent.tame_forward _ _ _ σ.prop.2⟩
  change (send T F {z}).f (f.abs.total.f v) i n σ = (send S E _).f v i n τ
  rw [AlgebraicBundleTruncation.Diagram.entry,AlgebraicBundleTruncation.Diagram.entry]
  exact AlgebraicBundleCompare.natural (E i) _ (F i) _ (f.map i) (v i n) τ σ (fun _ => rfl)
theorem relative : Map.Commutes f.rel (tame S E F f z) (integration S E (pre a z)) (integration T F z) := by
  intro v
  obtain ⟨u,rfl⟩ := AlgebraicBundleTruncation.Diagram.onto S v
  change integrate T F z (f.rel.f ((reduction S).f u)) = _
  rw [← AlgebraicBundleTruncation.Diagram.natural S f u,agrees]
  change _ = (tame S E F f z).f (integrate S E (pre a z) _)
  rw [agrees];exact absolute S E F f z u
end Change

end SharpPeriods.AlgebraicBundlePeriod


end

/-! ## Algebraic pullback pairs against the actual topological pushforward -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundlePeriod

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open AlgebraicBundleRelative AlgebraicBundleLimits AlgebraicBundleBase Weighted
open AlgebraicBundleTruncation (Clock Time)
open AlgebraicBundleTruncation.Diagram (send reduction)
variable {L : Type} [CommRing L] [Algebra ℂ L] {T : Rings L G} (F : T.Presentation)
    {a : K →ₐ[ℂ] L} (f : Morphism a S T) (z : Pt L)
variable [Algebra.FiniteType ℂ K] [Algebra.FiniteType ℂ L]
theorem homology_map (v : S.rel.H) :
    homology T F z (f.rel.h v) = (Change.topological S f z).h (homology S E (pre a z) v) := by
  apply (Inside.captures T F _ (captured T F z)).1
  rw [characterized,(Change.comparison S E F f z).classes,characterized,(Change.relative S E F f z).classes]
theorem natural (k) (v : S.H k) (b : Cycle T k z) :
    period T F z k (f.coho k v) b = period S E (pre a z) k v ((f.fiber z).betti k b) := by
  change Evaluation.pairing _ _ ((Inside.view z _).h (homology T F z (f.rel.h v.val))) _ = _
  rw [homology_map S E F f z,(Change.viewed S f z).classes]
  exact Evaluation.natural _ _ _ k _ b

end SharpPeriods.AlgebraicBundlePeriod


end

/-! ## Compatibility with specialization to ordinary differential forms on a fiber -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundlePeriod

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open AlgebraicBundleRelative AlgebraicBundleLimits AlgebraicBundleBase Weighted
open AlgebraicBundleTruncation (Clock Time)
open AlgebraicBundleTruncation.Diagram (send reduction)
variable {T : Rings ℂ G} (Y : T.Presentation) (g : Morphism x S T.abs)
theorem specialized : Map.Commutes g.rel (Special.right (E := E) Y g (mem_singleton x))
    (integration S E x) (T.integrate Y).total := by
  intro v
  obtain ⟨u,rfl⟩ := AlgebraicBundleTruncation.Diagram.onto S v
  have ee : g.rel.f ((reduction S).f u) = g.abs.total.f u := by
    rw [← AlgebraicBundleTruncation.Diagram.natural S g u]
    funext i n
    rw [AlgebraicBundleTruncation.Diagram.node]
    exact AlgebraicBundleTruncation.Diagram.unit _ _ _
  rw [ee]
  change _ = (Special.right (E := E) Y g _).f (integrate S E x _)
  rw [agrees]
  funext i n σ
  let τ : AlgebraicBundleCompare.simplex (E i) (Inside.locus S {x} i) n :=
    ⟨(g.point i).comp σ.val,fun _ => Special.lies g (mem_singleton x) i _,SmoothDescent.tame_forward _ _ _ σ.prop.2⟩
  change _ = (send S E {x}).f u i n τ
  rw [AlgebraicBundleTruncation.Diagram.entry]
  exact AlgebraicBundleCompare.natural (E i) _ (Y i) univ (g.map i) (u i n) τ σ (fun _ => rfl)
variable [Algebra.FiniteType ℂ K]
theorem compare (v : S.rel.H) :
    (Special.left g (mem_singleton x)).h (homology S E x v) = T.comparison Y (g.rel.h v) := by
  apply (T.captures Y).1
  rw [(Special.square (E := E) Y g _).classes,characterized,T.determines,(specialized S E Y g).classes]
theorem value (k) (v : S.H k) (b : T.space.Betti k) :
    period S E x k v (g.place.betti k b) = T.pair Y k (g.coho k v) b := by
  change Evaluation.pairing _ k ((Inside.view x _).h (homology S E x v.val)) _ = _
  have e := Evaluation.natural T.square (S.fiber_cancel x) g.place k ((Inside.view x (mem_singleton x)).h (homology S E x v.val)) b
  refine e.symm.trans ?_
  rw [← Map.trans]
  change Evaluation.pairing _ k ((Special.left g (mem_singleton x)).h (homology S E x v.val)) b = _
  rw [compare S E Y g]
  rfl

end SharpPeriods.AlgebraicBundlePeriod


end

/-! ## Integration and the arithmetic connection use the same functional -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundlePeriod

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open AlgebraicBundleRelative AlgebraicBundleLimits AlgebraicBundleBase Weighted
open AlgebraicBundleTruncation (Clock Time)
open AlgebraicBundleTruncation.Diagram (send reduction)
variable [Algebra.Smooth ℂ K] [∀i,Algebra.Smooth K (S.R i)] {k : ℕ} (A : AlgebraicBundleCut.Ready S k)
theorem realize (x : Pt K) (v : S.H k) (b : Cycle S k x) :
    period S E x k v b = A.value x v b := by
  let X := A.atPoint x
  let u := X.order.symm b
  have e : X.map.place.betti k u = b := X.order.apply_symm_apply b
  exact (congrArg (period S E x k v) e.symm).trans (value S E X.presentation X.map k v u)

structure Claims : Prop where
  base : ∀ {K L : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L] {G : Diagram.Shape}
    (S : Rings K G) (E : S.Presentation) (T : Rings L G) (F : T.Presentation)
    (a : K →ₐ[ℂ] L) (f : Morphism a S T) (z : Pt L) (k : ℕ) (v : S.H k) (b : Cycle T k z),
      period T F z k (f.coho k v) b = period S E (pre a z) k v ((f.fiber z).betti k b)
  continuation : ∀ {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] {G : Diagram.Shape}
    (S : Rings K G) (E : S.Presentation) {m} {D : Coframe.Coordinates ℂ K (Fin m)} (P : Clock D),
      Encoded S E P.p → Segment.Surjects S P.p 0 → ∀ (k : ℕ) (b : Section S k),Parallel S P.area k b →
      ∀ v : S.H k,ContinuousAt (fun i => period S E (P.p i) k v (b (P.p i))) 0
  connection : ∀ {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K] {G : Diagram.Shape}
    (S : Rings K G) [∀ i,Algebra.Smooth K (S.R i)] (E : S.Presentation) (k : ℕ)
    (A : AlgebraicBundleCut.Ready S k) (x : Pt K) (v : S.H k) (b : Cycle S k x),period S E x k v b = A.value x v b
theorem verified : Claims where
  base S E _ F _ f z k v b := natural S E F f z k v b
  continuation S E _ _ P ho hs _ b hb v := continuity S E P ho hs b hb v
  connection S _ E _ A x v b := realize S E A x v b

end SharpPeriods.AlgebraicBundlePeriod
