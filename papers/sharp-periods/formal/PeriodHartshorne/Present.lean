module

public import PeriodHartshorne.Realization

@[expose] public section

/-!
# From a formal cocycle to the chart cocycle

Evaluate the formal differential on a test germ.
The horizontal terms use functoriality and the
vertical term uses the first jet. This argument
also covers the equation in column k+1.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.DeRham SharpPeriods.Intrinsic Filter
open SharpPeriods.Diagram.Charted
open scoped Classical Topology

namespace SharpPeriods.Hartshorne.Realization

variable {G : Diagram.Shape} {a n k : ℕ} {K : Type} [CommRing K]
    {B : Diagram.Bundle G (RealSpace a)} {F : Diagram.Coordinates B} {R : Algebras G K} {U : Set (RealSpace a)}
    (M : Realization F R U) {t : RealSpace a} (ht : t ∈ U) {j i : G.Node}
    (g : RealSpace n → (B.fiber t).X j) (x : RealSpace n)
    (hg : ContDiffAt ℝ ⊤ ((F.place t j) ∘ g) x) (e : G.Edge i j)
    (he : ContDiffAt ℝ ⊤ ((F.place t i) ∘ (B.map i j e t) ∘ g) x)

theorem sample_arrow :
    M.sample ht (Diagram.Charted.test F t ((B.map i j e t) ∘ g) x he) (frame n) =
      (M.sample ht (Diagram.Charted.test F t g x hg) (frame n)).comp (R.map i j e) :=
  Reads.natural _ _ _ _ _ _ rfl (fun b => Eventually.of_forall fun y => M.arrows _ ht i j e b (g y))

theorem forward (v : R.Space n i) :
    M.eval ht (Diagram.Charted.test F t ((B.map i j e t) ∘ g) x he) (frame n) v =
      M.eval ht (Diagram.Charted.test F t g x hg) (frame n) (R.forward n i j e v) := by
  unfold eval Algebras.forward
  rw [Sample.on_transfer]
  simp only [M.sample_arrow ht g x hg e he]

variable (ha : ∀ i e, ContDiffAt ℝ ⊤ ((F.place t i) ∘ (B.map i j e t) ∘ g) x)
    {u : R.Cochain} {w : Representatives R} (hw : R.Represents u w)

include hw in
theorem differential :
    (M.forms w).equation t g x hg ha = M.eval ht (Diagram.Charted.test F t g x hg) (frame n) (R.diff u n j) := by
  unfold Diagram.Charted.Forms.equation Algebras.diff Algebras.horizontal
  rw [map_add,sign,M.vertical ht _ _ hw]
  refine congrArg₂ (· + ·) rfl ?_
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
  rw [scalar,M.read ht _ _ hw,M.forward ht g x hg e (ha i e)]

include hw ht in
theorem cocycle (hc : R.Closed k u) : (M.forms w).Cocycle t k := by
  refine ⟨M.smooth ht w,fun m i hi y z hy hz => ?_⟩
  rw [M.differential ht y z hy hz hw,hc m i hi,map_zero]

include hw ht in
theorem existence {d : ℕ} (T : Diagram.Geometry B k d) (hF : T.coords = F) (hv : t ∈ T.valid)
    (hc : R.Closed k u) : ∃! v : (B.fiber t).H k → ℂ, (M.forms w).ambient.Evaluates t k v := by
  subst F
  exact T.pairing t hv _ (M.cocycle ht hw hc).realizes

end SharpPeriods.Hartshorne.Realization

end

/-!
## Semialgebraic size of finite representatives

Only the chart coordinates of a finite representative
need semialgebraic graph descriptions. No finite
description of the whole formal series is required.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.DeRham SharpPeriods.Intrinsic
open SharpPeriods.Boxes SharpPeriods.Triangulating
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles.Size
open scoped Classical

namespace SharpPeriods.Hartshorne

variable {K A : Type} {a m n k N j : ℕ}

def line (f : RealSpace m → ℝ) : Set (RealSpace (m+1)) := {z | suffix z 0 = f (initial z)}

def Semi (f : RealSpace m → ℂ) := ∀ i, ∃ N, Signs (line (part i ∘ f)) N

theorem componentwise (f : RealSpace m → RealSpace n) (hn : Fits N j n)
    (hf : ∀ i, Low N j (· ∈ line (fun z => f z i))) : Low N (j+1) (· ∈ mapGraph univ f) := by
  have h (i : Fin n) : Low N j (fun z : RealSpace (m+n) => suffix z i = f (initial z) i) := by
    have hi : Copy (fun y : RealSpace n => fun _ : Fin 1 => y i) := ⟨fun _ => i,fun _ _ => rfl⟩
    refine ((hf i).copy ((Copy.left m n).append (hi.comp (Copy.right m n)))).iff fun z => ?_
    simp only [line,mem_ofPred_eq,initial_append,suffix_append]
  have he := Low.all (show Fits N j (Fintype.card (Fin n)) by rwa [Fintype.card_fin]) h
  refine he.iff fun z => ?_
  exact ⟨fun hh => ⟨mem_univ _,funext hh⟩,fun hh i => congrFun hh.2 i⟩

variable [CommRing A] (w : Raw A n) (V : A → RealSpace (a+m) → ℂ)

structure Small (N : ℕ) : Prop where
  width : width w ≤ N
  items : ∀ b ∈ elements w, ∀ i, Signs (line (part i ∘ V b)) N

variable {w V} in
theorem Small.mono {d : ℕ} (h : Small w V N) (he : N ≤ d) : Small w V d :=
  ⟨h.width.trans he,fun b hb i => (h.items b hb i).mono he⟩

theorem finite (h : ∀ b ∈ elements w, Semi (V b)) : ∃ N, Small w V N := by
  choose p hp using fun z : ↥(elements w) × Fin 2 => h z.1 z.1.2 z.2
  obtain ⟨d,hd⟩ := Finite.exists_le p
  exact ⟨max (width w) d,le_max_left _ _,fun b hb i =>
    (hp (⟨b,hb⟩,i)).mono ((hd _).trans (le_max_right _ _))⟩

variable {w V} in
theorem Small.bounded (h : Small w V N) : (atlas w V).Bounded N 1 := by
  have hd := Fits.start h.width
  refine ⟨(Fits.one N).widen (by decide),fun _ => hd.widen (by decide),fun _ => ?_⟩
  refine componentwise (grid (elements w) V) hd (fun i => ?_)
  let z := (offsets (elements w)).symm i
  exact Low.of_signs (h.items z.1 z.1.2 z.2) (Fits.start le_rfl)

namespace Realization

variable {G : Diagram.Shape} {K : Type} [CommRing K] {B : Diagram.Bundle G (RealSpace a)}
    {F : Diagram.Coordinates B} {R : Algebras G K} {U : Set (RealSpace a)}
    (M : Realization F R U) (w : Representatives R) (k : ℕ)

def Semialgebraic : Prop := ∀ i b, Semi (M.value i b)

def Bounded (N : ℕ) := ∀ n i, n+G.level i = k → Small (w n i) (M.value i) N

variable {M w k} in
theorem Bounded.forms (h : M.Bounded w k N) : (M.forms w).Bounded k N 1 :=
  fun n i hn => (h n i hn).bounded

theorem bounds (h : M.Semialgebraic) : ∃ d, ∀ N, d ≤ N → M.Bounded w k N := by
  have hv (z : Fin (k+1) × G.Node) : ∃ d, Small (w z.1 z.2) (M.value z.2) d :=
    finite _ _ (fun b _ => h _ b)
  choose p hp using hv
  obtain ⟨d,hd⟩ := Finite.exists_le p
  refine ⟨d,fun N hN n i hn => ?_⟩
  let z : Fin (k+1) × G.Node := (⟨n,by omega⟩,i)
  exact (hp z).mono ((hd z).trans hN)

end Realization

end SharpPeriods.Hartshorne

end

/-!
## Presentations of a formal algebraic pairing

The slot data only need to read the algebraic
rings on the parameter stratum being used. The
diagram can have singular fibers there.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles.Size SharpPeriods.Boxes
open scoped Classical

namespace SharpPeriods.Hartshorne

variable {G : Diagram.Shape} {a k d N : ℕ} {B : Diagram.Bundle G (RealSpace a)}

def enlarge (T : Diagram.Geometry B k d) (h : d ≤ N) : Diagram.Geometry B k N where
  coords := T.coords
  small := ⟨fun i => (T.small.size i).trans h,T.small.slots.trans h,T.small.degree.trans h,
    T.small.nodes.trans h,fun i j => (T.small.arrows i j).trans h⟩
  valid := T.valid
  guard := T.guard.mono h
  locus i := (T.locus i).mono h
  maps := T.maps.restrict Subset.rfl h
  cancel := T.cancel

structure Presentation (a : ℕ) where
  shape : Diagram.Shape
  bundle : Diagram.Bundle shape (RealSpace a)
  degree : ℕ
  size : ℕ
  geometry : Diagram.Geometry bundle degree size
  used : Set (RealSpace a)
  valid : used ⊆ geometry.valid
  base : Type
  [ring : CommRing base]
  algebra : Algebras shape base
  realization : Realization geometry.coords algebra used
  form : algebra.Cochain
  closed : algebra.Closed degree form
  code : Realization.Representatives algebra
  represents : algebra.Represents form code

attribute [instance] Presentation.ring

namespace Presentation

variable (P : Presentation a)

abbrev formChart := P.realization.forms P.code

theorem cocycle {t : RealSpace a} (ht : t ∈ P.used) : P.formChart.Cocycle t P.degree :=
  P.realization.cocycle ht P.represents P.closed

theorem existence {t : RealSpace a} (ht : t ∈ P.used) :
    ∃! v : (P.bundle.fiber t).H P.degree → ℂ, P.formChart.ambient.Evaluates t P.degree v :=
  P.geometry.pairing t (P.valid ht) _ (P.cocycle ht).realizes

def pairing : Diagram.Pairing a where
  shape := P.shape
  bundle := P.bundle
  dimension := P.degree
  value t := if h : t ∈ P.used then (P.existence h).choose else fun _ => 0

theorem evaluates {t : RealSpace a} (ht : t ∈ P.used) :
    P.formChart.ambient.Evaluates t P.degree (P.pairing.value t) := by
  simp only [pairing,dite_eq_left ht]
  exact (P.existence ht).choose_spec.1

structure Bounded (N : ℕ) : Prop where
  size : P.size ≤ N
  form : P.realization.Bounded P.code P.degree N

theorem bounds (h : P.realization.Semialgebraic) : ∃ d, ∀ N, d ≤ N → P.Bounded N := by
  obtain ⟨d,hd⟩ := P.realization.bounds P.code P.degree h
  exact ⟨max d P.size,fun N hN => ⟨(le_max_right _ _).trans hN,hd N ((le_max_left _ _).trans hN)⟩⟩

variable {P}

def Bounded.input (h : P.Bounded N) : Diagram.Charted.Input P.pairing N 1 :=
  ⟨enlarge P.geometry ((Fits.start h.size).widen (by decide : 0 ≤ 1)),P.formChart,h.form.forms⟩

theorem Bounded.computes (h : P.Bounded N) {t : RealSpace a} (ht : t ∈ P.used) : h.input.Computes t :=
  ⟨P.valid ht,(P.cocycle ht).regular,P.evaluates ht⟩

end Presentation

end SharpPeriods.Hartshorne