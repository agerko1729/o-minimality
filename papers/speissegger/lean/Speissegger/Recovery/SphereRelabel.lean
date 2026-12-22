module

public import Speissegger.Recovery.SphereParameter

@[expose] public section

/-! # Transporting ordered restrictions under a parameter embedding -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Sphere.Itinerary

set_option autoImplicit false

variable {A Q : Type} {p : A → Q} {a : A} {γ : ℝ → Space} {s t : ℝ}
  {b : Block A} {bs : List (Block A)}

def relabel (p : A → Q) (b : Block A) : Block Q :=
  ⟨placed p b.inlet,placed p b.inside,placed p b.outlet,placed p b.ambient⟩

theorem tracks_relabel (hp : Function.Injective p) :
    Tracks (p a) γ (bs.map (relabel p)) s t ↔ Tracks a γ bs s t := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,Tracks,relabel,placed_iff hp,ih]

theorem realizes_relabel {X : Space → Space} {x y : Space} (hp : Function.Injective p) :
    Realizes X (p a) (bs.map (relabel p)) x y ↔ Realizes X a bs x y := by
  simp only [Realizes,tracks_relabel hp]

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {V : A × Space → Space} {U : Q × Space → Space} {B : Set Q}
  {E : Set (A × Pair)} {L : Set Atom} {k : ℕ}

theorem relabel_named (hp : DefMap L univ p) (hb : b.Named L) : (relabel p b).Named L :=
  ⟨placed_definable hp hb.inlet,placed_definable hp hb.inside,
    placed_definable hp hb.outlet,placed_definable hp hb.ambient⟩

theorem relabel_suitable (h : Embeds V p B U) (hs : Suitable V E b) :
    Suitable U (placed p E) (relabel p b) := by
  intro q x y he
  obtain ⟨⟨m,x',y'⟩,hm,he⟩ := he
  have hq : p m = q := congrArg Prod.fst he
  have hxy : (x',y') = (x,y) := congrArg Prod.snd he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy
  subst q
  obtain ⟨c,hc,hv⟩ := h.rate m
  rcases hs m x' y' hm with ⟨n,hn,i,hi⟩ | hd
  · refine .inl ⟨n,hn,i,fun z hg hz => ?_⟩
    simp only [relabel,mem_union,placed_iff h.inj] at hz
    obtain ⟨hvis,hne⟩ := hi z hg hz
    refine ⟨hvis,?_⟩
    rw [hv.chart hn,map_smul]
    exact smul_ne_zero hc.ne' hne
  right
  simpa only [relabel,placed_slice h.inj] using hd

theorem depth_unplace (h : Embeds V p B U) (hd : Depth U (placed p E) (relabel p b) k) :
    Depth V E b k := by
  intro a γ T s t _ hγ he hs hst ht hx hi hy
  obtain ⟨c,hc,hv⟩ := h.rate a
  let f := Sphere.faster c γ
  have hf := hγ.faster hc hv
  rw [zero_div] at hf
  have e (t : ℝ) : f (t/c) = γ t := faster_div hc γ t
  have hz : f 0 = γ 0 := by simp [f,Sphere.faster]
  have hE : (p a,f 0,f (T/c)) ∈ placed p E := by
    rw [hz,e,placed_iff h.inj]
    exact he
  have h₀ : (p a,f (s/c)) ∈ placed p b.inlet := by rwa [e,placed_iff h.inj]
  have h₁ : (p a,f (t/c)) ∈ placed p b.outlet := by rwa [e,placed_iff h.inj]
  have hmid (q) (hq : q ∈ Ioo (s/c) (t/c)) : (p a,f q) ∈ placed p b.inside := by
    rw [placed_iff h.inj]
    exact hi _ ⟨(div_lt_iff₀ hc).mp hq.1,(lt_div_iff₀ hc).mp hq.2⟩
  have hrep := hd (p a) f (T/c) (s/c) (t/c) hf hE (div_nonneg hs hc.le)
    (div_lt_div_of_pos_right hst hc) (div_le_div_of_nonneg_right ht hc.le) h₀ hmid h₁
  change Report _ (sliceAt (placed p b.inside) (p a)) k (f (s/c)) (f (t/c)) at hrep
  rw [placed_slice h.inj,e,e] at hrep
  exact hrep.faster (inv_pos.mpr hc) (hv.symm hc)

theorem graph_unplace (h : Embeds V p B U) :
    graph V E bs = place p ⁻¹' graph U (placed p E) (bs.map (relabel p)) := by
  ext ⟨a,x,y⟩
  change ((a,x,y) ∈ E ∧ Realizes _ a bs x y) ↔
    (p a,x,y) ∈ placed p E ∧ Realizes (fun z => U (p a,z)) (p a) (bs.map (relabel p)) x y
  rw [placed_iff h.inj,realizes_relabel h.inj]
  obtain ⟨c,hc,hv⟩ := h.rate a
  exact and_congr_right fun _ =>
    ⟨fun h => h.faster hc hv,fun h => h.faster (inv_pos.mpr hc) (hv.symm hc)⟩

theorem embedded_graph (h : Embeds V p B U) (hE : Definable sourceAtoms E)
    (hbs : ∀ b ∈ bs, b.Named sourceAtoms) (hs : ∀ b ∈ bs, Suitable V E b) (hne : bs ≠ []) :
    (∃ n, ∀ b ∈ bs, Depth V E b n) ∧ Definable sourceAtoms (graph V E bs) := by
  let cs := bs.map (relabel p)
  have hpar : ∀ w ∈ placed p E, w.1 ∈ B := by
    rintro _ ⟨⟨m,z⟩,_,rfl⟩
    exact h.lands m
  have hcs : ∀ b ∈ cs, b.Named sourceAtoms ∧ Suitable U (placed p E) b := by
    intro q hq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    exact ⟨relabel_named h.param (hbs b hb),relabel_suitable h (hs b hb)⟩
  have hne' : cs ≠ [] := by simpa [cs] using hne
  obtain ⟨⟨n,hn⟩,hg,_⟩ := intrinsic_itinerary h.compact h.known h.analytic h.tangent hpar
    (placed_definable h.param hE) (fun b hb => (hcs b hb).1) (fun b hb => (hcs b hb).2) hne'
  refine ⟨⟨n,fun b hb => depth_unplace h (hn _ (List.mem_map.mpr ⟨b,hb,rfl⟩))⟩,?_⟩
  rw [graph_unplace h]
  exact (place_definable h.param).test hg

theorem embedded_itinerary (h : Embeds V p B U) (hE : Definable sourceAtoms E)
    (hbs : ∀ b ∈ bs, b.Named sourceAtoms) (hs : ∀ b ∈ bs, Suitable V E b) (hne : bs ≠ []) :
    (∃ n, ∀ b ∈ bs, Depth V E b n) ∧ Definable sourceAtoms (graph V E bs) ∧
      ∀ S, Definable sourceAtoms S → Definable sourceAtoms (firstGraph V E bs S) := by
  obtain ⟨hd,hg⟩ := embedded_graph h hE hbs hs hne
  refine ⟨hd,hg,fun S hS => ?_⟩
  have hstop := stop_blocks hbs hs hS
  have hk := (embedded_graph h hE (fun b hb => (hstop b hb).1) (fun b hb => (hstop b hb).2)
    (stop_ne_nil S hne)).2
  let q := DefMap.var (T := sourceAtoms) (X := A × Pair)
  rw [firstGraph_eq]
  exact hk.inter ((q.fst.pair q.snd.snd).test hS)

end Speissegger.Sphere.Itinerary
