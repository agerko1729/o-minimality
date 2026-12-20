module

public import PeriodAlgebraicBundleTruncation.Weights

@[expose] public section

/-! # Limits of weighted cocycles remain cocycles on the whole segment -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTruncation

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open AlgebraicBundleRelative AlgebraicBundleLimits AlgebraicBundleBase Weighted
open MeasureTheory
variable {m : ℕ} {D : Coframe.Coordinates ℂ K (Fin m)}
variable (P : Clock D) (v : S.absolute.E) (hv : Diagram.Relative S v)
namespace Slice
variable (a : Time)
def cochain : (Domain.total S E P.area).E := fun i _ σ => mass S E P v i σ a
include hv in
theorem cycle : (Domain.total S E P.area).d (cochain S E P v a)=0 := by
  let f := fun k => Diagram.scaled S E P.area (Cutoff.function P.τ a k) (S.absolute.d v)
  let A := Domain.select S E P.area
  have e : A.Limit atTop f (cochain S E P v a) := fun ⟨i,_,σ⟩ => approximate S E P v hv i σ a
  have t (k) : (Domain.total S E _).d (f k)=0 :=
    Diagram.closed S E _ _ D P.τ (P.align S) hv
  refine A.separate _ fun i => ?_
  have h := A.converge e (finite_d _ _ i)
  change Tendsto (fun k => A.val i ((Domain.total S E _).d (f k))) _ _ at h
  have hg : (fun k => A.val i ((Domain.total S E _).d (f k))) = fun _ => 0 :=
    funext fun k => by rw [t,map_zero]
  rw [hg] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

abbrev lift (u : W ⊆ P.area) (i : G.Node) (n) (σ : ↥(((Inside.tame S E W).sets i).pick n)) : simplex S E P i n :=
  ⟨σ.val,fun x => u (σ.prop.1 x),σ.prop.2⟩
include hv in
theorem low (u : W ⊆ P.area) (hu : ∀x∈W,P.r x≤a) :
    (Domain.cut S E u).f (cochain S E P v a) =
      (Domain.cut S E u).f ((Domain.total S E _).d ((Diagram.send S E P.area).f v)) := by
  rw [Map.chain]
  funext i n σ
  let z := lift S E P u i n σ
  change mass S E P v i z a = (Diagram.send S E P.area).f (S.absolute.d v) i n z
  rw [Diagram.entry,Level.eqn]
  exact Portion.low _ _ _ (null S E P v hv i z) (fun t => hu _ (σ.prop.1 _))
theorem high (u : W ⊆ P.area) (hu : ∀x∈W,a≤P.r x) :
    (Domain.cut S E u).f (cochain S E P v a)=0 := by
  funext i n σ
  let z := lift S E P u i n σ
  change mass S E P v i z a=0
  exact Portion.high _ _ _ (fun t => hu _ (σ.prop.1 _))
include hv in
theorem fixed (u : W ⊆ P.area) (t : Time) (hu : ∀x∈W,P.r x=t) :
    (Domain.cut S E u).f (cochain S E P v a)=0 := by
  funext i n σ
  let z := lift S E P u i n σ
  change mass S E P v i z a=0
  apply integral_eq_zero_of_ae
  filter_upwards [null S E P v hv i z t] with y he
  have ht : clock S E P i z y=t := hu _ (σ.prop.1 _)
  rw [Portion.data,he ht,ite_self];rfl
end Slice

end SharpPeriods.AlgebraicBundleTruncation


end

/-! ## Transported fiber integrals have axial limits -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTruncation

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open AlgebraicBundleRelative AlgebraicBundleLimits AlgebraicBundleBase Weighted
open MeasureTheory
variable {m : ℕ} {D : Coframe.Coordinates ℂ K (Fin m)}
variable (P : Clock D) (v : S.absolute.E) (hv : Diagram.Relative S v)
def truncate : Truncations S E ((Diagram.send S E P.area).f v) where
  value a := ⟨Slice.cochain S E P v a,Slice.cycle S E P v hv a⟩
  converges := fun ⟨i,_,σ⟩ => Slice.small S E P v hv i σ
  end' a := Slice.fixed S E P v hv a _ 0 (by rintro _ rfl;exact P.retract _)
  low a := Slice.low S E P v hv a _ (by rintro _ ⟨t,ht,rfl⟩;rwa [P.retract])
  high a := Slice.high S E P v a _ (by rintro _ ⟨t,ht,rfl⟩;rwa [P.retract])

theorem restriction (h : W⊆O) : (Domain.cut S E h).f ((Diagram.send S E O).f v)=(Diagram.send S E W).f v := by
  funext i n σ
  let τ : AlgebraicBundleCompare.simplex (E i) (Inside.locus S O i) n := ⟨σ.val,fun z => h (σ.prop.1 z),σ.prop.2⟩
  change (Diagram.send S E O).f v i n τ = _
  rw [Diagram.entry,Diagram.entry]
  have e := AlgebraicBundleCompare.natural (E i) _ (E i) _ (AlgHom.id ℂ _) (v i n) τ σ (fun _ => rfl)
  rw [DeRham.pull_id] at e
  exact e.symm

def value (h : Domain.Captured S E) (k) (x : Pt K) (a : Cycle S k x) :=
  Domain.single S E h k a ((Diagram.send S E {x}).f v)
include hv in
theorem limit (h : Domain.Captured S E) (ho : Encoded S E P.p) (hs : Segment.Surjects S P.p 0)
    {k} (b : Section S k) (hb : Parallel S P.area k b) :
    ContinuousAt (fun i => value S E v h k (P.p i) (b (P.p i))) 0 := by
  have ht := continuity S E h ho P.r P.retract hs b hb _ (truncate S E P v hv)
  have e : Domain.result S E h b ((Diagram.send S E P.area).f v) =
      (fun i => value S E v h k (P.p i) (b (P.p i))) := by
    funext i
    exact congrArg (Domain.single S E h k (b (P.p i))) (restriction S E v (singleton_subset_iff.mpr (mem_range_self i)))
  rwa [e] at ht

structure Claims : Prop where
  period : ∀ {K : Type} [CommRing K] [Algebra ℂ K] {G : SharpPeriods.Diagram.Shape}
    (S : Rings K G) (E : S.Presentation) {n : ℕ} {D : Coframe.Coordinates ℂ K (Fin n)}
    (P : Clock D) (v : S.absolute.E),Diagram.Relative S v → ∀ h : Domain.Captured S E,Encoded S E P.p →
    Segment.Surjects S P.p 0 → ∀ (k : ℕ) (b : Section S k),Parallel S P.area k b →
    ContinuousAt (fun i => value S E v h k (P.p i) (b (P.p i))) 0
theorem verified : Claims := ⟨fun S E _ _ P v hv h ho hs _ b hb => limit S E P v hv h ho hs b hb⟩

end SharpPeriods.AlgebraicBundleTruncation
