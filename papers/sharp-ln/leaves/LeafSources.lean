import LeafDescent
import LeafGeometry

/-!
# Compact sources for arbitrary products of Rolle constraints

Adapt `SharpPfaffian.Geometry.RelativeProducts` and `RelativeEstimate`
with local equations and the transverse path argument of `LeafDescent`.
The format passed to the base is independent of its component exponent.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Rolle

open LN Filtration Presentation Extension Set Filter Function Module
open scoped Topology

open Triangular (cost_univ cost_project BaseBound padded padding le_padded padded_mono
  relativePower startFormat startDegree atSource atSource_le margin signs_cost)

variable {m n k F G D d : ℕ} {A : Assignment} {W : Set (RealSpace m)}
  {P : System W}

theorem Kernels.restrict (h : Kernels A P F D) {S : Set (RealSpace m)} (hs : S ⊆ W) :
    Kernels A (P.restrict hs) F D := by
  intro i
  obtain ⟨X,hX,he⟩ := h i
  exact ⟨X,hX,fun _ hx => he _ (hs hx)⟩

def Copies (A : Assignment) (P : System W) (F D : ℕ) : Prop :=
  ∀ k (e : Fin m ↪ Fin k) (i : Fin m),
    ∃ X, Cost A (k+k) X (F+(k+k)) D ∧
      ∀ x, project e x ∈ W → ∀ v, join (x,v) ∈ X ↔ P.row i (project e x) (project e v) = 0

theorem Copies.mono (h : Copies A P F D) (hf : F ≤ G) (hd : D ≤ d) : Copies A P G d := by
  intro k e i
  obtain ⟨X,hX,he⟩ := h k e i
  exact ⟨X,hX.enlarge (by omega) hd,he⟩

theorem Kernels.copies (h : Kernels A P F D) (hm : m+m ≤ F) : Copies A P F (D+2) := by
  intro k e i
  obtain ⟨X,hX,he⟩ := h i
  refine ⟨_,cost_project hX hm (joinIndex e e),fun x hx v => ?_⟩
  rw [mem_preimage,project_join]
  exact he _ hx _

theorem Copies.kernels (h : Copies A P F D) : Kernels A P (F+(m+m)) D :=
  h m (Function.Embedding.refl _)

theorem Copies.free : Copies A (System.free m) F D := fun _ _ _ =>
  ⟨univ,cost_univ (by omega),fun _ _ _ => iff_of_true (mem_univ _) rfl⟩

theorem Copies.product {V : Set (RealSpace n)} {Q : System V}
    (h : Copies A P F D) (h' : Copies A Q F D) : Copies A (P.product Q) F D := by
  intro k e
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · obtain ⟨X,hX,he⟩ := h k ((left m n).trans e) i
    refine ⟨X,hX,fun x hx v => ?_⟩
    simp only [System.row,System.product,Condition.pull,Fin.append_left]
    exact he x hx.1 v
  · obtain ⟨X,hX,he⟩ := h' k ((right m n).trans e) i
    refine ⟨X,hX,fun x hx v => ?_⟩
    simp only [System.row,System.product,Condition.pull,Fin.append_right]
    exact he x hx.2 v

/-- A product of closed base cuts is another closed base cut.
The model is only required to hold on that cut. -/
theorem relative_product {H : Set (RealSpace m)} {b : ℕ}
    (h : BlockProduct (RelativeBlocks A) m W H b F D) :
    ∃ K : Set (RealSpace m), IsClosed K ∧
      (∀ k (e : Fin m ↪ Fin k), Cost A k (project e ⁻¹' K) (F+k) (3*D)) ∧
      ∃ P : System K, Copies A P F (3*D) ∧ H = K ∩ P.locus m := by
  induction h with
  | free m =>
    refine ⟨univ,isClosed_univ,fun k e => cost_univ (by omega),System.free m,Copies.free,?_⟩
    rw [System.free_locus,inter_univ]
  | block h =>
    cases h with
    | @block m F D K P hm hc hK hP =>
      refine ⟨K,hc,?_,P,(hP.copies hm).mono (by omega) (by omega),rfl⟩
      exact fun k e => (cost_project hK (by omega) e).enlarge (by omega) (by omega)
  | @prod m n b₁ b₂ f₁ f₂ d₁ d₂ W₁ H₁ W₂ H₂ _ _ ih ih' =>
    obtain ⟨K,hK,hc,P,hp,rfl⟩ := ih
    obtain ⟨L,hL,hd,Q,hq,rfl⟩ := ih'
    refine ⟨joinSet K L,(hK.preimage (continuous_project _)).inter (hL.preimage (continuous_project _)),
      ?_,P.product Q,(hp.mono (by omega) (by omega)).product (hq.mono (by omega) (by omega)),?_⟩
    · intro k e
      exact ((hc k ((left m n).trans e)).inter (hd k ((right m n).trans e))).enlarge (by omega) (by omega)
    · rw [P.product_locus]; ext; exact and_and_and_comm

/-- Any compact restriction at known base costs is a source.
The extra degree pays for the outer polynomial box. -/
theorem relative_source {K : Set (RealSpace m)} (P : System W)
    (hm : m+m ≤ F) (hk : IsCompact K) (hw : K ⊆ W) (hK : Cost A m K F D)
    (hr : Kernels A P F D) :
    sources (RelativeBlocks A) m (K ∩ P.locus m) (F+1) (D+2*m+3) := by
  obtain ⟨a,b,hab⟩ := compact_box ⟨K,hk⟩
  have hb : RelativeBlocks A m univ (K ∩ P.locus m) F D :=
    .block (P.restrict hw) hm hk.isClosed hK (hr.restrict hw)
  exact ⟨by omega,univ,_,1,_,_,2*m+2,⟨Icc a b,isCompact_Icc⟩,.block hb,by omega,by omega,
    by omega,by omega,subset_univ _,signs_box a b,(inter_eq_right.mpr (inter_subset_left.trans hab)).symm⟩

variable {u q e : ℕ → ℕ}

/-- One cost on the test and all prefix rows restricts the number of
parameters used for the coordinate tests. -/
def baseCost (A : Assignment) (P : System W) (F D : ℕ) (K : Set (RealSpace m)) : Prop :=
  m+m ≤ F ∧ Kernels A P F D ∧ Cost A m K F D

theorem BaseGeometry.descent (h : BaseGeometry A u q) (hb : BaseBound A e) (P : System W) :
    Descent P (baseCost A P) (padded u) (padded q) e := by
  constructor
  · exact fun F D K hc hk _ => hb _ _ _ ⟨K,hk⟩ hc.2.2
  rintro F D K ⟨hm,hr,hK⟩ hk hw
  obtain ⟨s,hs,he,ht⟩ := h m F D W P ⟨K,hk⟩ hm hw hK hr
  have hp := padding q F D
  refine ⟨s,hs.trans (by omega),he,?_⟩
  intro T hT B hB
  obtain ⟨hl,hc⟩ := ht T hT
  obtain ⟨v⟩ := margin (by omega : m ≤ u F + F) (hc.enlarge (Nat.le_add_right _ _) le_rfl) hl
  obtain ⟨k,hk⟩ := v.capture B hB
  let d := D + 5*(D+2)^q F + 36*m + 40
  have hd : d+2 ≤ (D+2)^padded q F := by unfold d; omega
  have hf : u F + F + 4*m + 4 ≤ padded u F := by unfold padded; omega
  refine ⟨d,v.compact k,hd,⟨by omega,hr.mono (by omega) (by unfold d; omega),?_⟩,
    (v.compact k).isCompact,hk,v.compact_subset _⟩
  exact (v.compact_cost (by omega) k).enlarge hf (by unfold d; omega)

theorem BaseGeometry.bound (h : BaseGeometry A u q) (hb : BaseBound A e)
    (hq : Monotone q) (he : Monotone e) (P : System W)
    {K : Set (RealSpace m)} (hk : IsCompact K) (hw : K ⊆ W)
    (hc : baseCost A P F D K) {j : ℕ} (hj : j ≤ m) :
    b₀ (K ∩ P.locus j) ≤ (↑((D+2)^relativePower u q e F) : ℕ∞) :=
  (h.descent hb P).bound (le_padded u) (padded_mono hq) he hj (hj.trans ((Nat.le_add_right _ _).trans hc.1))
    hc hk hw

/-- Convert any primitive source into one compact base test
on a product of constraints, with costs independent of its real parameters. -/
theorem source_model {X : Set (RealSpace m)} (h : sources (RelativeBlocks A) m X F D) :
    ∃ (W : Set (RealSpace m)) (P : System W) (K : Compact m) (d : ℕ),
      d+2 ≤ (D+2)^startDegree F ∧ (K : Set (RealSpace m)) ⊆ W ∧
      baseCost A P (startFormat F) d (K : Set (RealSpace m)) ∧
      X = (K : Set (RealSpace m)) ∩ P.locus m := by
  obtain ⟨hm,V,H,b,f,d,c,S,hB,_,hf,hd,_,_,hc,rfl⟩ := h
  obtain ⟨W,hW,hw,P,hp,rfl⟩ := relative_product hB
  let K : Compact m := ⟨(S : Set (RealSpace m)) ∩ W,S.isCompact.inter_right hW⟩
  let d' := 3*D + (D+2)^(3*F+4)
  have hS : Cost A m (S : Set (RealSpace m)) (m+1) ((D+2)^(3*F+4)) :=
    (signs_cost (hc.mono (show c ≤ D by omega))).enlarge le_rfl
      (Nat.pow_le_pow_right (by omega) (by unfold FiberDescent.componentExponent; omega))
  have hA : Cost A m W (f+m) (3*d) := hw m (Function.Embedding.refl _)
  have hK : Cost A m (K : Set (RealSpace m)) (startFormat F) d' :=
    (hS.inter hA).enlarge (by unfold startFormat; omega) (by unfold d'; omega)
  have hD := padding (fun m => 3*m+4) F D
  change 64*((D+2)^(3*F+4)+D+F+1) ≤ (D+2)^startDegree F at hD
  exact ⟨W,P,K,d',by unfold d'; omega,inter_subset_right,
    ⟨by unfold startFormat; omega,hp.kernels.mono (by unfold startFormat; omega) (by unfold d'; omega),hK⟩,
    (inter_assoc _ _ _).symm⟩

theorem BaseGeometry.sources (h : BaseGeometry A u q) (hb : BaseBound A e)
    (hq : Monotone q) (he : Monotone e) :
    SourceEstimate (RelativeBlocks A) (atSource (relativePower u q e)) := by
  intro m X F D hx
  obtain ⟨W,P,K,d,hd,hw,hc,rfl⟩ := source_model hx
  exact (h.bound hb hq he P K.isCompact hw hc le_rfl).trans (Nat.cast_le.mpr (atSource_le _ hd))


end SharpLN.Rolle
