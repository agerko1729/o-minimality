module

public import Speissegger.COne.SphereDepth
public import Speissegger.COne.SphereUnique

@[expose] public section

/-! # Ordered spherical C¹ passages and first hits -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin
open Speissegger.Sphere Speissegger.Sphere.Itinerary

namespace Speissegger.COne.Spherical

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {E : Set (A × Pair)} {bs : List (Block A)} {S : Set (A × Space)}

theorem ProjectedData.certificates_definable (hV : ProjectedData V)
    (hbs : ∀ b ∈ bs, b.Named sourceAtoms) (n : ℕ) :
    Definable sourceAtoms (certificates univ V n bs) := by
  induction bs with
  | nil =>
    let p := DefMap.var (T := sourceAtoms) (X := A × Pair)
    exact (p.fst.test .full).inter (space_eq p.snd.fst p.snd.snd)
  | cons b bs ih =>
    have h := hbs b (by simp)
    have hrest := ih (fun k hk => hbs k (List.mem_cons_of_mem _ hk))
    have hr := hV.reports_definable h.inside n
    let p := DefMap.var (T := sourceAtoms) (X := (A × Pair) × Space)
    have he : certificates univ V n (b::bs) = {w | ∃ z, (w.1,w.2.1) ∈ b.inlet ∧
        (w.1,w.2.1,z) ∈ reports univ V b.inside n ∧ (w.1,z) ∈ b.outlet ∧
        (w.1,z,w.2.2) ∈ certificates univ V n bs} := by
      ext ⟨m,x,y⟩
      constructor
      · rintro ⟨hm,z,hx,hp,hz,ht⟩
        exact ⟨z,hx,⟨hm,hp⟩,hz,hm,ht⟩
      rintro ⟨z,hx,⟨hm,hp⟩,hz,_,ht⟩
      exact ⟨hm,z,hx,hp,hz,ht⟩
    rw [he]
    exact (((p.fst.fst.pair p.fst.snd.fst).test h.inlet).inter
      (((p.fst.fst.pair (p.fst.snd.fst.pair p.snd)).test hr).inter
      (((p.fst.fst.pair p.snd).test h.outlet).inter
        ((p.fst.fst.pair (p.snd.pair p.fst.snd.snd)).test hrest)))).ex

theorem ProjectedData.graph_of_depth (hV : ProjectedData V) (hE : Definable sourceAtoms E)
    (hbs : ∀ b ∈ bs, b.Named sourceAtoms) {n : ℕ} (hd : ∀ b ∈ bs, Depth V E b n) (hne : bs ≠ []) :
    Definable sourceAtoms (graph V E bs) := by
  have he : graph V E bs = E ∩ certificates univ V n bs := by
    refine Set.ext fun ⟨a,x,y⟩ => and_congr_right fun he => ⟨?_,fun hc => hc.2.realizes (hV.tangent a) hne⟩
    rintro ⟨T,γ,hγ,rfl,rfl,htrack⟩
    exact ⟨mem_univ _,htrack.certificate hγ he le_rfl le_rfl hd⟩
  rw [he]
  exact hE.inter (hV.certificates_definable hbs n)

theorem ProjectedData.itinerary (hV : ProjectedData V) (hE : Definable sourceAtoms E)
    (hbs : ∀ b ∈ bs, b.Named sourceAtoms) (hs : ∀ b ∈ bs, Suitable V E b) (hne : bs ≠ []) :
    (∃ n, ∀ b ∈ bs, Depth V E b n) ∧ Definable sourceAtoms (graph V E bs) ∧
      ∀ S, Definable sourceAtoms S → Definable sourceAtoms (firstGraph V E bs S) := by
  obtain ⟨n,hn⟩ := hV.itinerary_depth (fun b h => (hbs b h).ambient) hs
  refine ⟨⟨n,hn⟩,hV.graph_of_depth hE hbs hn hne,fun S hS => ?_⟩
  have h := stop_blocks hbs hs hS
  obtain ⟨m,hb⟩ := hV.itinerary_depth (fun b hk => (h b hk).1.ambient) (fun b hk => (h b hk).2)
  let p := DefMap.var (T := sourceAtoms) (X := A × Pair)
  rw [firstGraph_eq]
  exact (hV.graph_of_depth hE (fun b hk => (h b hk).1) hb (stop_ne_nil S hne)).inter
    ((p.fst.pair p.snd.snd).test hS)

theorem ProjectedData.unique (hV : ProjectedData V) {a : A} {F : Set (A × Pair)}
    {cs : List (Block A)} {x y z : Space}
    (h : (a,x,y) ∈ firstGraph V E bs S) (k : (a,x,z) ∈ firstGraph V F cs S) : y = z := by
  have hn (n) (hn : n ∈ globe) : Regular (chartField n (fun z => V (a,z))) := by
    rw [← projected_eq (mem_univ a) hn]
    exact hV.regular (a,n)
  exact firstGraph_unique (hV.tangent _) hn h k

end Speissegger.COne.Spherical
