module

public import PeriodAlgebraicBundleTransport.Forms

@[expose] public section

/-! # Singular cochains supported over a chosen part of the base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTransport

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open scoped AffineRings Topology
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) (O : Set (Pt K))

namespace Inside
abbrev locus (i) := S.projection i ⁻¹' O
abbrev full : Site S.space where
  sets i := Cochains.ordinary (locus S O i)
  closed i j e n σ h y := by
    change S.projection i (S.pointMap i j e (σ y)) ∈ O
    rw [S.preserves];exact h y
abbrev tame : Site S.space where
  sets i := kind (E i) (locus S O i)
  closed i j e _ _ h := ⟨(full S O).closed i j e _ _ h.1,SmoothDescent.tame_forward (E i) (E j) (S.abs.map i j e) h.2⟩

def comparison : ((full S O).block S.square).Morphism ((tame S E O).block S.square) where
  map i := Cochains.comparison (frame (E i)).map (locus S O i)
  commutes _ _ _ _ := rfl
def Captures := ∀ i,Cochains.Captures (frame (E i)) (locus S O i)
theorem captures (h : Captures S E O) : Bijective (comparison S E O).total.h :=
  (comparison S E O).quasi fun i => (h i).bijective

abbrev ordinary := (full S O).total S.square
abbrev active := (tame S E O).total S.square

variable {S O} {D : Diagram.System G} (d : D.Cancel)
def Maps (p : D.Morphism S.space) := ∀ i x,p.map i x ∈ locus S O i
def pull (p : D.Morphism S.space) (h : Maps (O := O) p) :=
  (AlgebraicBundleDiagram.full D).pull (full S O) p d S.square (fun i _ _ _ _ => h i _)
def fiber (S : Rings K G) (x : Pt K) : (S.bundle.fiber x).Morphism S.space where
  map _ := ⟨Subtype.val,continuous_subtype_val⟩
  comm _ _ _ := ContinuousMap.ext fun _ => rfl
theorem maps {x : Pt K} (hx : x ∈ O) : Maps (O := O) (fiber S x) := by
  intro i y
  show S.projection i y.val ∈ O
  rw [y.prop];exact hx
def view (x : Pt K) (h : x ∈ O) :=
  (pull (S.fiber_cancel x) (fiber S x) (maps h)).total
def pair (k : ℕ) (x : Pt K) (h : x ∈ O) :=
  (Evaluation.pairing (S.fiber_cancel x) k).comp (view x h).h
def family {I : Type} [TopologicalSpace I] (S : Rings K G) (p : I → Pt K) :
    (S.bundle.pull p (S.joint p)).Morphism S.space where
  map _ := ⟨fun y => y.val.2,continuous_snd.comp continuous_subtype_val⟩
  comm _ _ _ := ContinuousMap.ext fun _ => rfl
theorem through {I : Type} [TopologicalSpace I] (p : I → Pt K) (h : ∀ i,p i ∈ O) :
    Maps (O := O) (family S p) := by
  intro i y
  show S.projection i y.val.2 ∈ O
  rw [y.prop];exact h _
end Inside

end SharpPeriods.AlgebraicBundleTransport


end

/-! ## Constancy of an ordinary class on cycles related by homology over a path -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTransport

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open scoped AffineRings Topology
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) (O : Set (Pt K))

abbrev Cycle (k) (x) := (S.bundle.fiber x).Betti k
abbrev Section (k) := ∀x,Cycle S k x
def Related {x y} (γ : Path x y) (k) (a : Cycle S k x) (b : Cycle S k y) :=
  S.bundle.Travels γ k (((S.bundle.fiber x).identify k).symm a) (((S.bundle.fiber y).identify k).symm b)
def Parallel (k) (b : Section S k) :=
  ∀ x y (γ : Path x y),(∀ i,γ i ∈ O) → Related S γ k (b x) (b y)

namespace Inside
variable {S O}
abbrev familyView {I : Type} [TopologicalSpace I] (p : I → Pt K) (h : ∀ i,p i ∈ O) :=
  (pull (S.pull_cancel p) (family S p) (through p h)).total
theorem regard {I : Type} [TopologicalSpace I] (p : I → Pt K) (h : ∀ i,p i ∈ O)
    (i : I) {x : Pt K} (he : p i=x) (hx : x∈O) (k) (v : (ordinary S O).H) (b : Cycle S k x) :
    pair k x hx v b = Evaluation.pairing (S.pull_cancel p) k ((familyView p h).h v)
      ((S.bundle.includeAt p (S.joint p) i he).betti k b) := by
  let L := S.bundle.includeAt p (S.joint p) i he
  let q := (Evaluation.map (S.fiber_cancel x) (S.pull_cancel p) L).total
  have e : (view x hx).h v = q.h ((familyView p h).h v) := by
    obtain ⟨w,rfl⟩ := (ordinary S O).onto v
    rw [Map.cls,Map.cls,Map.cls]
    apply congrArg _;apply Subtype.ext
    funext a n σ
    apply congrArg (w.val a n);rfl
  unfold pair;rw [LinearMap.comp_apply,e]
  exact Evaluation.natural _ _ L k _ b

theorem travels {x y} (γ : Path x y) (h : ∀i,γ i ∈ O) (hx : x∈O) (hy : y∈O)
    (k) (v : (ordinary S O).H) (a : Cycle S k x) (b : Cycle S k y) (t : Related S γ k a b) :
    pair k x hx v a = pair k y hy v b := by
  rw [regard γ h 0 γ.source,regard γ h 1 γ.target]
  let α := ((S.bundle.fiber x).identify k).symm a
  let β := ((S.bundle.fiber y).identify k).symm b
  rw [show a = (S.bundle.fiber x).identify k α from (Equiv.apply_symm_apply ..).symm,
      show b = (S.bundle.fiber y).identify k β from (Equiv.apply_symm_apply ..).symm,
      Diagram.System.Morphism.betti_apply,Diagram.System.Morphism.betti_apply]
  obtain ⟨_,e⟩ := t
  rw [e]
end Inside

end SharpPeriods.AlgebraicBundleTransport
