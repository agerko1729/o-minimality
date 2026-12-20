module

public import PeriodAlgebraicBundleTransport.Column

@[expose] public section

/-! # Open coordinates on the space of complex characters -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTransport

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
open AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization AlgebraicBundleSheet
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} {S : Rings K G}
    [∀i,Algebra.Smooth K (S.R i)] {k : ℕ} (A : Ready S k)

open scoped AffineRings Topology
variable {E : S.Presentation} {O : Set (Pt K)} {w : Pt K → Fin A.r → ℂ}

open Filter SharpLN.LN Horizontal
open scoped Matrix

variable {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n)) (p : Pt K)
structure Window where
  B : Emb K
  Q : Variation.Chart B (Variation.Coordinates.centered D.x p)
  center : Q.point 0=B.store p
  isOpen : IsOpen (B.store ⁻¹' Q.region)
namespace Window
variable {D p} (C : Window D p)
abbrev region := C.B.store ⁻¹' C.Q.region
abbrev o := p ∘ D.x
abbrev y := Flow.y D.x (o (D := D) (p := p))
theorem index (x : Pt K) :
    Variation.Sheet.position C.B (Variation.Coordinates.centered D.x p) (C.B.store x) = y (D := D) (p := p) x := by
  funext i
  change C.B.value _ _ = x (D.x i) - p (D.x i)
  rw [C.B.value_store,Variation.Coordinates.centered,map_sub,x.commutes];rfl
theorem origin : p ∈ C.region := by
  change C.B.store p ∈ C.Q.region
  rw [← C.center];exact C.Q.into C.Q.origin
theorem inside {x} (hx : x∈C.region) : y (D := D) (p := p) x ∈ C.Q.domain := by
  rw [← C.index];exact C.Q.onto hx
def place (x : Space n) := if hx:x∈C.Q.domain then C.Q.character hx else p
theorem store {x} (hx : x∈C.Q.domain) : C.B.store (C.place x)=C.Q.point x := by
  rw [place,dite_eq_left hx];exact C.B.store_point _
theorem image {x} (hx : x∈C.Q.domain) : C.place x∈C.region := by
  change C.B.store _ ∈ C.Q.region;rw [C.store hx];exact C.Q.into hx
theorem center_eq : C.place 0 = p := C.B.injective ((C.store C.Q.origin).trans C.center)
theorem left {x} (hx : x∈C.Q.domain) : y (D := D) (p := p) (C.place x)=x := by
  rw [← C.index,C.store hx,C.Q.left _ hx]
theorem right {x} (hx : x∈C.region) : C.place (y (D := D) (p := p) x) = x := by
  apply C.B.injective;rw [C.store (C.inside hx),← C.index,C.Q.right _ hx]
theorem value {x} (hx : x∈C.region) (b : K) : C.Q.val b (y (D := D) (p := p) x) = x b := by
  rw [← C.index,Variation.Chart.val,comp_apply,C.Q.right _ hx,C.B.value_store]
theorem continuous : ContinuousOn C.place C.Q.domain :=
  (frame C.B).embedding.continuousOn_iff.mpr (C.Q.continuous.congr fun _ hx => C.store hx)

variable (D p) [Algebra.Smooth ℂ K]
theorem exists_window (hO : IsOpen O) (hp : p∈O) : ∃ C : Window D p,C.region ⊆ O := by
  let _ := p.toRingHom.domain_nontrivial
  let B := AffineRings.affine K
  obtain ⟨U,hU,he⟩ := (frame B).embedding.isInducing.isOpen_iff.mp hO
  have hu : B.store p ∈ U := (show p∈(frame B).map ⁻¹' U from he.symm ▸ hp)
  obtain ⟨Q,e,q,hq⟩ := Variation.SmoothBase.smooth_chart B p (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hu)) (coordinates D)
  have ho : IsOpen (B.store ⁻¹' Q.region) := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have ht : Tendsto B.store (𝓝 x) (𝓝[B.locus ⊥] (B.store x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨B.continuous_store.continuousAt,Eventually.of_forall fun _ => B.store_mem bot_le⟩
    exact ht (hq _ hx)
  exact ⟨⟨B,Q,e,ho⟩,fun _ hx => he ▸ q hx⟩
end Window

end SharpPeriods.AlgebraicBundleTransport


end

/-! ## Compact exhaustions and paths on coordinate lines -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTransport

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
open AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization AlgebraicBundleSheet
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} {S : Rings K G}
    [∀i,Algebra.Smooth K (S.R i)] {k : ℕ} (A : Ready S k)

open scoped AffineRings Topology
variable {E : S.Presentation} {O : Set (Pt K)} {w : Pt K → Fin A.r → ℂ}

open Filter SharpLN.LN Horizontal
open scoped Matrix

namespace Window
open Stokes.Description
variable {n : ℕ} {D : Coframe.Coordinates ℂ K (Fin n)} {p : Pt K} (C : Window D p) (x : Space n) (i : Fin n)
def fixed := {s : Pt K | ∀ j : {j // j≠i},s (D.x j) = x j + p (D.x j)}
abbrev line := fixed (D := D) (p := p) x i ∩ C.region
omit [∀i,Algebra.Smooth K (S.R i)] in
theorem captures (E : S.Presentation) : Inside.Captures S E (C.line x i) := by
  intro v
  let B := E v
  let L := Inside.locus S (fixed (D := D) (p := p) x i) v
  have he : (frame B).map '' L =
      {z : B.Ambient | z ∈ (frame B).map '' univ ∧
        ∀ j : {j // j≠i},B.value (t (S.R v) D j) z = x j + p (D.x j)} := by
    ext z;constructor
    · rintro ⟨s,h,rfl⟩
      refine ⟨⟨s,mem_univ _,rfl⟩,fun j => ?_⟩
      exact (B.value_store _ s).trans (h j)
    rintro ⟨⟨s,_,rfl⟩,h⟩
    refine ⟨s,fun j => ?_,rfl⟩
    exact (B.value_store _ s).symm.trans (h j)
  have hd : Cochains.Describes (frame B) L := by
    unfold Cochains.Describes;rw [he]
    exact (AlgebraicBundleSheet.full B).both (Described.all fun j : {j // j≠i} =>
      (B.polynomial (t (S.R v) D j)).eqv (AffineRings.CPoly.const (x j + p (D.x j))))
  exact hd.relative (C.isOpen.preimage (S.projection v).continuous)
variable {x} (hx : x∈C.Q.domain)
def path : Path (C.place (ray i x 0)) (C.place x) where
  toFun u := C.place (ray i x (u.val:ℂ))
  continuous_toFun :=
    C.continuous.comp_continuous (ray_continuous i |>.comp (continuous_const.prodMk continuous_subtype_val))
      (fun u : unitInterval => C.Q.stable i x hx u.val u.2)
  source' := by simp
  target' := by simp [ray]
theorem path_mem (s : unitInterval) : C.path i hx s ∈ C.line x i := by
  have h := C.Q.stable i x hx s.val s.2
  refine ⟨fun j => ?_,C.image h⟩
  have e := (congrFun (C.left h) j).trans (ray_off i x _ j.2)
  exact sub_eq_iff_eq_add.mp e
end Window

end SharpPeriods.AlgebraicBundleTransport


end

/-! ## The dual fundamental matrix on a chart -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTransport

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
open AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization AlgebraicBundleSheet
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} {S : Rings K G}
    [∀i,Algebra.Smooth K (S.R i)] {k : ℕ} (A : Ready S k)

open scoped AffineRings Topology
variable {E : S.Presentation} {O : Set (Pt K)} {w : Pt K → Fin A.r → ℂ}

open Filter SharpLN.LN Horizontal
open scoped Matrix

theorem system : Variation.System (connection A) A.D.component (matrix A) (FreeConnection.standard K A.r) := by
  intro i j
  rw [AlgebraicBundleRealization.derivative,show FreeConnection.standard K A.r j = Pi.single j 1 from Pi.basisFun_apply _ _ _]
  have e := (Pi.basisFun K (Fin A.r)).sum_repr (der A i (Pi.single j 1))
  simpa only [AlgebraicBundleRealization.matrix,FreeConnection.standard,Pi.basisFun_repr] using e.symm
theorem flat : Variation.curvature A.D.component (matrix A) :=
  Variation.System.flat (coordinates A.D) (system A) (FreeConnection.standard K A.r).linearIndependent
namespace Window
variable {p : Pt K} (C : Window A.D p)
abbrev coord := Flow.y A.D.x (p ∘ A.D.x)
abbrev mat := C.Q.coefficients (matrix A)
theorem connected : Horizontal.Connection (mat A C) C.Q.domain :=
  C.Q.connected ((coordinates A.D).center p) _ (flat A)
variable {H : Space A.n → Exponential.Mat A.r} (hH : Horizontal.Fundamental C.Q.domain (Horizontal.dual (mat A C)) H)
    (j : Fin A.r) (x : Space A.n) (i : Fin A.n)

abbrev dualRow (H : Space A.n → Exponential.Mat A.r) (j : Fin A.r) (x : Space A.n) := (H x).col j
omit [∀i,Algebra.Smooth K (S.R i)] in
theorem axis : Column.Axis A (C.line x i) i := by
  intro l hl a ha b hb
  exact (ha.1 ⟨l,hl⟩).trans (hb.1 ⟨l,hl⟩).symm
include hH in
theorem hol : Flow.Hol A.D.x (p ∘ A.D.x) (dualRow A H j) (C.line x i) :=
  fun _ hz l => hH.1 l j _ (C.inside hz.2)
include hH in
theorem dual : Column.Dual A (C.line x i) (p ∘ A.D.x) (dualRow A H j) i := by
  intro z hz l
  have e := congrArg (fun X : Exponential.Mat A.r => X l j) (hH.2.1 _ (C.inside hz.2) i)
  let t := coord (p := p) A z
  change Horizontal.direction i (fun y => H y l j) t = _
  refine e.trans ?_
  change (∑b,(-C.Q.val (matrix A i b l) t) * H t b j) = -(∑b,H t b j * z (matrix A i b l))
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [C.value hz.2,neg_mul,mul_comm]
end Window

end SharpPeriods.AlgebraicBundleTransport


end

/-! ## Analytic fundamental solutions recover the actual integration row -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTransport

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
open AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization AlgebraicBundleSheet
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} {S : Rings K G}
    [∀i,Algebra.Smooth K (S.R i)] {k : ℕ} (A : Ready S k)

open scoped AffineRings Topology
variable {E : S.Presentation} {O : Set (Pt K)} {w : Pt K → Fin A.r → ℂ}

open Filter SharpLN.LN Horizontal
open scoped Matrix

variable [Algebra.Smooth ℂ K]
def row (β : Section S k) (x : Pt K) := A.row x (β x)
namespace Window
variable {p : Pt K} (C : Window A.D p) (β : Section S k) (hb : Parallel S C.region k β)
    {J H : Space A.n → Exponential.Mat A.r}
    (hJ : Horizontal.Fundamental C.Q.domain (mat A C) J)
    (hH : Horizontal.Fundamental C.Q.domain (Horizontal.dual (mat A C)) H)
abbrev valueAt := row A β ∘ C.place
include hb hH in
theorem constant : ∀ x ∈ C.Q.domain,(H x)ᵀ *ᵥ valueAt A C β x = row A β p := by
  let _ : ∀i,Algebra.Smooth ℂ (S.R i) := fun i => Algebra.Smooth.comp ℂ K _
  let E : S.Presentation := fun i => AffineRings.affine (S.R i)
  have hi : (H 0)ᵀ *ᵥ valueAt A C β 0 = row A β p := by
    simp only [hH.2.2,Matrix.transpose_one,Matrix.one_mulVec,valueAt,comp_apply,C.center_eq]
  refine Horizontal.origin_induction C.Q.stable hi fun x hx i hy => ?_
  let y := ray i x 0
  have hy' : y ∈ C.Q.domain := by simpa only [Complex.ofReal_zero] using C.Q.stable i x hx 0 ⟨le_rfl,zero_le_one⟩
  let γ := C.path i hx
  have e : Related S γ k (β (C.place y)) (β (C.place x)) :=
    hb _ _ γ (fun u => (C.path_mem i hx u).2)
  rw [← hy]
  funext j
  have q := Column.step A (p ∘ A.D.x) _ i (hol A C hH j x i) (axis A C x i)
    (dual A C hH j x i) (C.captures x i E) γ (C.path_mem i hx) _ _ e
  have hx' : Column.y A (p ∘ A.D.x) (C.place x) = x := C.left hx
  have hy'' : Column.y A (p ∘ A.D.x) (C.place y) = y := C.left hy'
  rw [hx',hy''] at q
  exact q.symm

include hb hJ in
theorem represent (x : Pt K) (hx : x∈C.region) : row A β x = J (coord (p := p) A x) *ᵥ row A β p := by
  let g := connected A C
  obtain ⟨H,hH⟩ := g.dual.fundamental
  let s := coord (p := p) A x
  have hs : s∈C.Q.domain := C.inside hx
  have hinv : J s * (H s)ᵀ = 1 := mul_eq_one_comm.mp (g.leftInverse hJ hH s hs)
  have ht := constant A C β hb hH s hs
  change (H s)ᵀ *ᵥ row A β (C.place s) = _ at ht
  rw [C.right hx] at ht
  rw [← ht,Matrix.mulVec_mulVec,hinv,Matrix.one_mulVec]

include hb in
theorem horizontal : ∃ u,Horizontal.Section C.Q.domain (mat A C) u ∧
    ∀ x ∈ C.region,row A β x = u (coord (p := p) A x) := by
  obtain ⟨J,hJ⟩ := (connected A C).fundamental
  exact ⟨_,hJ.apply (row A β p),represent A C β hb hJ⟩
end Window

end SharpPeriods.AlgebraicBundleTransport
