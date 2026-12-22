module

public import Speissegger.Frechet.Cuts
public import Speissegger.Frechet.Nearby

@[expose] public section

/-!
# Local passages for jointly analytic planar families

There is no restriction on the singularities in the interior of
the reference path. The ambient field need only be jointly analytic
at the points of the path, at the single reference parameter.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns
namespace Speissegger.Frechet
open Itinerary

set_option autoImplicit false

variable {A : Type} {V : A × Plane → Plane} {E : Set (A × Ends)}
  {bs : List (Block A)} {n : ℕ} {γ : ℝ → Plane} {a : A}

theorem Split.chain {X : Plane → Plane} {H : Set Plane} {η : ℝ → Plane} {u v : ℝ}
    (h : Split X η n u v) (hv : Segment X H η u v) : Chain X H n (η u) (η v) := by
  induction n generalizing u v with
  | zero => obtain ⟨i,hi⟩ := h; exact hv.leg i hi
  | succ n ih =>
    rcases h with h | ⟨r,hr,h,k⟩
    · exact .inl (ih h hv)
    exact .inr ⟨η r,hv.inside _ hr,ih h (hv.restrict le_rfl hr.1 hr.2.le),
      ih k (hv.restrict hr.1.le hr.2 le_rfl)⟩

theorem SplitDepth.depth {b : Block A} (h : SplitDepth V E b n) : Depth V E b n := by
  intro a η T s t X hv he hs hst ht hx hi hy
  exact (h a η T s t hv he hs hst ht hx hi hy).chain
    ⟨hst,fun _ h => hv.deriv _ (Icc_subset_Icc hs ht h),
      fun _ h => hv.regular _ (Icc_subset_Icc hs ht h),hi⟩

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {B : Set A}

theorem patch_graph (hb : Definable sourceAtoms B) (hE : Definable sourceAtoms E)
    (he : E ⊆ Prod.fst ⁻¹' B) (hn : bs ≠ []) (hk : ∀ b ∈ bs, Charted V B b)
    (hd : ∀ b ∈ bs, SplitDepth V E b n) : Definable sourceAtoms (graph V E bs) := by
  let c : ℝ → Plane := fun _ => 0
  have hc : DefMap sourceAtoms I c :=
    (DefMap.const (0:Plane)).restrict (def_interval DefMap.var) (subset_univ _)
  have h := patch_passages (M := Gauge.standard) hb (reference_const hb hc continuousOn_const) hE he hn hk hd .empty
  convert h.ex using 1
  apply Set.ext
  rintro ⟨a,x,y⟩
  constructor
  · rintro ⟨he,T,η,h,hx,hy,ht⟩
    have hε : Itinerary.Near c η 0 1 0 T (distance c (η ∘ linear 0 T)+1) :=
      (physical_distance continuousOn_const h).mpr (lt_add_one _)
    exact ⟨_,he,T,η,h,hx,hy,ht,fun _ _ he => he,hε⟩
  rintro ⟨e,he,T,η,h,hx,hy,ht,_⟩
  exact ⟨he,T,η,h,hx,hy,ht⟩

theorem patch_first (hb : Definable sourceAtoms B) (hE : Definable sourceAtoms E)
    (he : E ⊆ Prod.fst ⁻¹' B) (hn : bs ≠ []) (hk : ∀ b ∈ bs, Charted V B b)
    (hd : ∀ b ∈ bs, SplitDepth V E b n) {S : Set (A × Plane)} (hS : Definable sourceAtoms S) :
    Definable sourceAtoms (firstGraph V E bs S) := by
  rw [firstGraph_eq]
  let p := DefMap.var (T := sourceAtoms) (X := A × Ends)
  exact (patch_graph hb hE he (stop_ne_nil S hn) (charted_stop hk hS) (depth_stop hd)).inter
    ((p.fst.pair p.snd.snd).test hS)

/-- No definability of the reference path is needed. -/
theorem analytic_neighborhoods (hc : ContinuousOn γ I) (hv : ∀ t ∈ I, AnalyticAt ℝ V (a,γ t))
    (hx : V (a,γ 0) ≠ 0) (hy : V (a,γ 1) ≠ 0) : Itinerary.Localized V a γ := by
  intro ε hε
  obtain ⟨B,_,hb,δ,hδ,E,he,hcs,hn,hE,hs,hk,⟨n,hd⟩,hh⟩ := local_blocks hc hv hx hy hε
  exact ⟨δ,hδ,E,he,hcs,hn,hE,fun b hm => ⟨(hk b hm).1.1,(hk b hm).2⟩,
    ⟨n,fun b hm => (hd b hm).depth⟩,patch_graph hb hE hs hn (fun b hm => (hk b hm).1) hd,
    fun _ hS => patch_first hb hE hs hn (fun b hm => (hk b hm).1) hd hS,hh⟩

/-- Exact oriented neighborhoods for definable reference paths. -/
theorem analytic_local {M : Gauge} (hm : M.Compatible) (hg : DefMap sourceAtoms I γ) (hc : ContinuousOn γ I)
    (hv : ∀ t ∈ I, AnalyticAt ℝ V (a,γ t)) (hx : V (a,γ 0) ≠ 0) (hy : V (a,γ 1) ≠ 0) :
    Local M V a γ := by
  obtain ⟨B,_,hb,δ,hδ,E,_,cs,hn,hE,hs,hk,⟨n,hd⟩,hh⟩ := local_blocks hc hv hx hy zero_lt_one
  exact local_of_itinerary hm hc hδ
    (fun _ hS => patch_passages hb (reference_const hb hg hc) hE hs hn (fun b hm => (hk b hm).1) hd hS)
    (fun a' T η => (hh a' T η).1)

end Speissegger.Frechet
