module

public import Speissegger.COne.Split
public import Speissegger.Recovery.Universal
public import Speissegger.ItineraryNeighborhood

@[expose] public section

/-!
# Ordered planar C¹ passages

The full itinerary may contain loops. An individual
passage in an open region with connected frontier needs
neither interface to be on that frontier.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns Speissegger.Itinerary

namespace Speissegger.COne.Planar

set_option autoImplicit false

variable {A : Type} {V : A × Plane → Plane}
  {a : A} {bs : List (Block A)} {E : Set (A × Ends)} {S : Set (A × Plane)}

theorem firstGraph_unique (hr : Regular (fun z => V (a,z))) {F : Set (A × Ends)}
    {cs : List (Block A)} {x y z : Plane}
    (h : (a,x,y) ∈ firstGraph V E bs S) (k : (a,x,z) ∈ firstGraph V F cs S) : y = z := by
  obtain ⟨_,hy,T,u,hu,h₀,h₁,_,ha⟩ := h
  obtain ⟨_,hz,U,v,hv,k₀,k₁,_,ka⟩ := k
  let X := fun z : Plane => V (a,z)
  have H (t) (ht : t ∈ Icc 0 (min T U)) : Solution X u t := by
    have ht' := Icc_subset_Icc_right (min_le_left T U) ht
    exact ⟨hu.deriv _ ht',hr _ (hu.regular _ ht')⟩
  have G (t) (ht : t ∈ Icc 0 (min T U)) : Solution X v t := by
    have ht' := Icc_subset_Icc_right (min_le_right T U) ht
    exact ⟨hv.deriv _ ht',hr _ (hv.regular _ ht')⟩
  have he := Solution.unique H G (h₀.trans k₀.symm)
    (right_mem_Icc.mpr (le_min hu.lt.le hv.lt.le))
  rcases lt_trichotomy T U with hl | rfl | hr
  · rw [min_eq_left hl.le,h₁] at he
    exact (ka _ ⟨hu.lt,hl⟩ (he ▸ hy)).elim
  · simpa only [min_self,h₁,k₁] using he
  rw [min_eq_right hr.le,k₁] at he
  exact (ha _ ⟨hv.lt,hr⟩ (he.symm ▸ hz)).elim

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {L : Set Atom}

theorem certificates_definable (hm : Recovery.MonotoneFamily L V)
    (hbs : ∀ b ∈ bs, b.Named L) (n : ℕ) : Definable L (certificates V n bs) := by
  induction bs with
  | nil =>
    let p := DefMap.var (T := L) (X := A × Ends)
    exact plane_eq p.snd.fst p.snd.snd
  | cons b bs ih =>
    have h := hbs b (by simp)
    have hrest := ih (fun k hk => hbs k (List.mem_cons_of_mem _ hk))
    have hc := Recovery.global_chains hm h.inside n
    let p := DefMap.var (T := L) (X := (A × Ends) × Plane)
    exact (((p.fst.fst.pair p.fst.snd.fst).test h.inlet).inter
      (((p.fst.fst.pair (p.fst.snd.fst.pair p.snd)).test hc).inter
      (((p.fst.fst.pair p.snd).test h.outlet).inter
        ((p.fst.fst.pair (p.snd.pair p.fst.snd.snd)).test hrest)))).ex

theorem graph_of_depth (hm : Recovery.MonotoneFamily L V) (hE : Definable L E)
    (hbs : ∀ b ∈ bs, b.Named L) {n : ℕ} (hd : ∀ b ∈ bs, Depth V E b n) (hne : bs ≠ []) :
    Definable L (graph V E bs) := by
  have he : graph V E bs = E ∩ certificates V n bs := by
    refine Set.ext fun ⟨a,x,y⟩ => and_congr_right fun he => ⟨?_,fun hc => hc.realizes hne⟩
    rintro ⟨T,γ,hγ,rfl,rfl,htrack⟩
    exact htrack.certificate hγ he le_rfl le_rfl hd
  rw [he]
  exact hE.inter (certificates_definable hm hbs n)

theorem itinerary (ht : Tests L) (hm : Recovery.MonotoneFamily L V)
    (hr : ∀ a, Regular (fun z => V (a,z))) (hv : DefMap L univ V) (hE : Definable L E)
    (hbs : ∀ b ∈ bs, b.Named L) (hs : ∀ b ∈ bs, Suitable V E b) (hne : bs ≠ []) :
    (∃ n, ∀ b ∈ bs, Depth V E b n) ∧ Definable L (graph V E bs) ∧
      ∀ S, Definable L S → Definable L (firstGraph V E bs S) := by
  have bound (cs : List (Block A)) (hcn : ∀ b ∈ cs, b.Named L) (hcs : ∀ b ∈ cs, Suitable V E b) :
      ∃ n, ∀ b ∈ cs, Depth V E b n := by
    obtain ⟨n,hn⟩ := global_split ht hr hv (fun b h => (hcn b h).ambient) hcs
    exact ⟨n,fun b h => (hn b h).depth⟩
  obtain ⟨n,hn⟩ := bound bs hbs hs
  refine ⟨⟨n,hn⟩,graph_of_depth hm hE hbs hn hne,fun S hS => ?_⟩
  have h := stop_blocks hbs hs hS
  obtain ⟨m,hb⟩ := bound (stop S bs) (fun b hk => (h b hk).1) (fun b hk => (h b hk).2)
  let p := DefMap.var (T := L) (X := A × Ends)
  rw [firstGraph_eq]
  exact (graph_of_depth hm hE (fun b hk => (h b hk).1) hb (stop_ne_nil S hne)).inter
    ((p.fst.pair p.snd.snd).test hS)

theorem localized {γ : ℝ → Plane} (hm : Recovery.MonotoneFamily sourceAtoms V)
    (hr : ∀ a, Regular (fun z => V (a,z))) (hv : DefMap sourceAtoms univ V)
    (hc : ContinuousOn γ (Icc 0 1))
    (h₀ : ContinuousAt V (a,γ 0)) (h₁ : ContinuousAt V (a,γ 1))
    (hx : V (a,γ 0) ≠ 0) (hy : V (a,γ 1) ≠ 0) : Localized V a γ := by
  intro ε hε
  obtain ⟨E,he,hE,ρ,hρ,hs⟩ := endpoint_neighborhood (L := sourceAtoms) h₀ h₁ hx hy
  obtain ⟨μ,hμ,hsub⟩ := Metric.mem_nhds_iff.mp he
  let δ := min ε (min ρ μ) / 4
  have hδ : 0 < δ := div_pos (lt_min hε (lt_min hρ hμ)) (by norm_num)
  have hδ₁ : δ+(δ+δ) ≤ ε := by
    have hh : 4*δ ≤ ε := by dsimp [δ]; linarith [min_le_left ε (min ρ μ)]
    linarith
  have hδ₂ : 4*δ ≤ min ρ μ := by dsimp [δ]; linarith [min_le_right ε (min ρ μ)]
  have hδρ : δ+δ ≤ ρ := by linarith [min_le_left ρ μ]
  have hδμ : δ ≤ μ := by linarith [min_le_right ρ μ]
  obtain ⟨cs,hcs⟩ := balls_cover hc zero_lt_one hδ
  let bs := ballWord (A := A) (δ+δ) cs
  have hn : bs ≠ [] := by simpa [bs,ballWord] using hcs.ne_nil zero_lt_one
  have hd : ∀ b ∈ bs, b.Named sourceAtoms ∧ Suitable V E b := by
    intro b hb
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨ballBlock_named _ _,hs _ (add_pos hδ hδ) hδρ c⟩
  obtain ⟨hdepth,hgraph,hfirst⟩ := itinerary source_tests hm hr hv hE
    (fun b hb => (hd b hb).1) (fun b hb => (hd b hb).2) hn
  refine ⟨δ,hδ,E,he,cs,hn,hE,hd,hdepth,hgraph,hfirst,fun a' T η => ⟨?_,?_⟩⟩
  · intro ha hnear
    have htrack := (inBalls_tracks a').mp (hcs.near hnear)
    refine ⟨hsub ?_,htrack⟩
    obtain ⟨f,_,_,hf₀,hf₁,hdist⟩ := hnear
    have hleft := hdist 0 (left_mem_Icc.mpr zero_le_one)
    have hright := hdist 1 (right_mem_Icc.mpr zero_le_one)
    rw [hf₀] at hleft
    rw [hf₁] at hright
    change max (dist a' a) (max (dist (η 0) (γ 0)) (dist (η T) (γ 1))) < μ
    exact (max_lt ha (max_lt hleft hright)).trans_le hδμ
  intro ht
  exact hcs.matching ((inBalls_tracks a').mpr ht) (hcs.ne_nil zero_lt_one) hδ₁

end Speissegger.COne.Planar
