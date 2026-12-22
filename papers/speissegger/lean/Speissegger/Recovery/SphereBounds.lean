module

public import Speissegger.Recovery.SphereVisit

@[expose] public section

/-!
# A uniform certificate for a physical itinerary

The permitted endpoint pairs may depend on all the parameters. For each
permitted pair a block may use either a nonvanishing coordinate or a
larger open set with preconnected frontier, missed by both endpoints.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin Speissegger.Recovery

namespace Speissegger.Sphere.Itinerary

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {L : Set Atom} {B : Set A}

/-- One of the two geometric alternatives must hold for an allowed
parameter and pair of *whole-trajectory* endpoints. -/
def Suitable (V : A × Space → Space) (E : Set (A × Pair)) (b : Block A) : Prop :=
  ∀ a x y, (a,x,y) ∈ E →
    (∃ n ∈ globe, ∃ i : Bool, ∀ z ∈ globe, (a,z) ∈ b.inlet ∪ b.inside ∪ b.outlet →
      z ∈ visible n ∧ Geometry.axis i (chartField n (fun p => V (a,p)) (read n z)) ≠ 0) ∨
    (let D := sliceAt b.ambient a
     IsClosed (globe \ D) ∧ IsPreconnected (border D) ∧ x ∉ D ∧ y ∉ D ∧
       sliceAt b.inside a ∩ globe ⊆ D)

structure Block.Named (L : Set Atom) (b : Block A) : Prop where
  inlet : Definable L b.inlet
  inside : Definable L b.inside
  outlet : Definable L b.outlet
  ambient : Definable L b.ambient

def Depth (V : A × Space → Space) (E : Set (A × Pair)) (b : Block A) (n : ℕ) : Prop :=
  ∀ (a : A) (γ : ℝ → Space) (T s t : ℝ),
    let X := fun p => V (a,p)
    Segment X univ γ 0 T → (a,γ 0,γ T) ∈ E → 0 ≤ s → s < t → t ≤ T →
    (a,γ s) ∈ b.inlet → (∀ q ∈ Ioo s t, (a,γ q) ∈ b.inside) → (a,γ t) ∈ b.outlet →
    Report X (sliceAt b.inside a) n (γ s) (γ t)

variable {E : Set (A × Pair)} {b : Block A} {bs : List (Block A)} {m n : ℕ}

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem Depth.mono (h : Depth V E b n) (hn : n ≤ m) : Depth V E b m :=
  fun a γ T s t hγ he hs hst ht hx hi hy =>
    (h a γ T s t hγ he hs hst ht hx hi hy).mono hn

theorem block_depth (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ globe)) (htan : ∀ a ∈ B, Tangent (fun z => V (a,z)))
    (hpar : ∀ w ∈ E, w.1 ∈ B)
    (hu : Definable sourceAtoms b.ambient) (hsuit : Suitable V E b) : ∃ n, Depth V E b n := by
  obtain ⟨n,hn⟩ := visit_depth hB hb ha htan hu
  refine ⟨n,fun a γ T s t hγ he hs hst ht hx hi hy => ?_⟩
  let X := fun p => V (a,p)
  have hseg : Segment X (sliceAt b.inside a) γ s t :=
    ⟨hst,fun _ hz => hγ.deriv _ (Icc_subset_Icc hs ht hz),
      fun _ hz => hγ.regular _ (Icc_subset_Icc hs ht hz),hi,fun _ hz => hγ.surface (Icc_subset_Icc hs ht hz)⟩
  have hab : a ∈ B := hpar _ he
  rcases hsuit a _ _ he with ⟨p,hp,i,hu⟩ | ⟨ho,hc,h₀,h₁,hsub⟩
  · have hq (q) (hq : q ∈ Icc s t) :
        γ q ∈ visible p ∧ Geometry.axis i (chartField p X (read p (γ q))) ≠ 0 := by
      apply hu _ (hseg.surface hq)
      rcases hq.1.eq_or_lt with rfl | hl
      · exact .inl (.inl hx)
      rcases hq.2.eq_or_lt with rfl | hr
      · exact .inr hy
      exact .inl (.inr (hi _ ⟨hl,hr⟩))
    have hmiss : pole p ∉ γ '' Icc s t := by rintro ⟨q,hq',heq⟩; exact (hq _ hq').1.2 heq
    have hk := (read_segment hp (htan _ hab) hseg hmiss).leg i (fun q hq' => (hq _ hq').2)
    exact ⟨p,hp,_,_,paint_read hp (hq _ (left_mem_Icc.mpr hst.le)).1,
      paint_read hp (hq _ (right_mem_Icc.mpr hst.le)).1,hk.chain n⟩
  exact hn a hab γ T s t _ hγ ho hc h₀ h₁ hs ht hseg hsub

theorem itinerary_depth (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ globe)) (htan : ∀ a ∈ B, Tangent (fun z => V (a,z)))
    (hpar : ∀ w ∈ E, w.1 ∈ B)
    (hu : ∀ b ∈ bs, Definable sourceAtoms b.ambient) (hs : ∀ b ∈ bs, Suitable V E b) :
    ∃ n, ∀ b ∈ bs, Depth V E b n := by
  induction bs with
  | nil => exact ⟨0,by simp⟩
  | cons b bs ih =>
    obtain ⟨n,hn⟩ := block_depth hB hb ha htan hpar (hu b (by simp)) (hs b (by simp))
    obtain ⟨m,hm⟩ := ih (fun k hk => hu k (List.mem_cons_of_mem _ hk))
      (fun k hk => hs k (List.mem_cons_of_mem _ hk))
    refine ⟨max n m,fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hn.mono (le_max_left _ _)
    exact (hm _ hk).mono (le_max_right _ _)

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem Tracks.certificate {a : A} {γ : ℝ → Space} {T s t : ℝ}
    (h : Tracks a γ bs s t) (hγ : Segment (fun p => V (a,p)) univ γ 0 T)
    (he : (a,γ 0,γ T) ∈ E) (hs : 0 ≤ s) (ht : t ≤ T)
    (hd : ∀ b ∈ bs, Depth V E b n) :
    Certificate (fun p => V (a,p)) a n bs (γ s) (γ t) := by
  induction bs generalizing s with
  | nil => exact congrArg γ h
  | cons b bs ih =>
    obtain ⟨r,hr,hx,hi,hy,hrest⟩ := h
    have hc := hd b (by simp) a γ T s r hγ he hs hr (hrest.le.trans ht) hx hi hy
    exact ⟨γ r,hx,hc,hy,ih hrest (hs.trans hr.le)
      (fun k hk => hd k (List.mem_cons_of_mem _ hk))⟩

theorem bounded_iff (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ globe)) (htan : ∀ a ∈ B, Tangent (fun z => V (a,z)))
    (hpar : ∀ w ∈ E, w.1 ∈ B)
    (hu : ∀ b ∈ bs, Definable sourceAtoms b.ambient) (hs : ∀ b ∈ bs, Suitable V E b)
    (hne : bs ≠ []) :
    ∃ n, ∀ a x y, (a,x,y) ∈ E →
      (Realizes (fun p => V (a,p)) a bs x y ↔
       Certificate (fun p => V (a,p)) a n bs x y) := by
  obtain ⟨n,hn⟩ := itinerary_depth hB hb ha htan hpar hu hs
  refine ⟨n,fun a x y he => ⟨?_,fun hc => hc.realizes (htan a (hpar _ he)) hne⟩⟩
  rintro ⟨T,γ,hγ,rfl,rfl,htrack⟩
  exact htrack.certificate hγ he le_rfl le_rfl hn

end Speissegger.Sphere.Itinerary

