module

public import Speissegger.LocalCycles

/-!
# Checks on the localized returns and whole-surface isolation

The joint verification includes the axiom audit for this theorem.
-/

noncomputable section
open Set Filter Topology FirstOrder.Language.Structure
open Speissegger.Question Speissegger.CycleQuestion
open Speissegger.LocalCycles (OpenOn)
open Speissegger.FamilyQuestion (Given Names fibre)
set_option autoImplicit false

namespace Independent

example (k m : ℕ) (W : Set (Data k × Plane)) (R : Set (((Fin m → ℝ) × Data k) × Plane))
    (a : Data k) (b : Fin m → ℝ) (u v : ℝ) :
    ((b,a),u,v) ∈ Speissegger.LocalCycles.graph (plane k) univ univ id W R ↔
      ∃ (T : ℝ) (η : ℝ → Plane), 0 < T ∧ (η 0).1 = u ∧ (η T).1 = v ∧
        (a,η 0) ∈ W ∧ (a,η T) ∈ W ∧ (∀ t ∈ Ioo 0 T, (a,η t) ∉ W) ∧
        (∀ t ∈ Icc 0 T, ((b,a),η t) ∈ R) ∧
        (∀ t ∈ Icc 0 T, HasDerivAt η (plane k (a,η t)) t) ∧ ∀ t ∈ Icc 0 T, plane k (a,η t) ≠ 0 := by
  simp only [Speissegger.LocalCycles.graph,mem_ofPred_eq,Speissegger.LocalCycles.passage,id_eq,image_id']
  constructor
  · rintro ⟨x,y,hx,hy,hu,hv,T,η,⟨ht,hd,hn,hi,_⟩,h₀,h₁,hr⟩
    exact ⟨T,η,ht,h₀.symm ▸ hu,h₁.symm ▸ hv,h₀.symm ▸ hx,h₁.symm ▸ hy,fun t h => (hi t h).2,hr,hd,hn⟩
  rintro ⟨T,η,ht,hu,hv,hx,hy,hi,hr,hd,hn⟩
  exact ⟨η 0,η T,hx,hy,hu,hv,T,η,⟨ht,hd,hn,fun t h => ⟨mem_univ _,hi t h⟩,fun _ _ => mem_univ _⟩,rfl,rfl,hr⟩

lemma sphere_open {H : Set Space} (h : IsOpen {z : sphere | z.val ∈ H}) : OpenOn sphere H := by
  obtain ⟨U,ho,he⟩ := isOpen_induced_iff.mp h
  refine ⟨U,ho,Set.ext fun x => and_congr_right fun hx => ?_⟩
  exact (Set.ext_iff.mp he ⟨x,hx⟩).symm

example : ∃ (d : germs → ℝ) (P : Predicates), OMinimal (language (functions d) P) ∧
    ∀ k, ∃ (F : Finset Space) (m : ℕ) (W : Space → Fin m → Set (Data k × Plane)),
      (∀ a C, Orbit sphere (fun z => compactified k (a,z)) C →
        ∃ n ∈ F, pole n ∉ C ∧ ∃ i, (C ∩ sectionImage (fromChart n) (W n i) a).Nonempty) ∧
      ∀ (l : ℕ) (R : Set (((Fin l → ℝ) × Data k) × Space)), Given (language (functions d) P) R →
        ∀ n ∈ F, ∀ i,
          let G := Speissegger.LocalCycles.graph (compactified k) sphere (sphere \ {pole n}) (fromChart n) (W n i) R
          Names (language (functions d) P) G ∧
          ∀ b a, IsOpen {z : sphere | ((b,a),z.val) ∈ R} → ∀ u,
            (((b,a),u,u) ∈ G ∧ ∀ᶠ v in 𝓝 u, ((b,a),v,v) ∈ G → v = u) ↔
              ∃ x, (a,x) ∈ W n i ∧ x.1 = u ∧
                ∃ C, LimitCycle sphere (fun z => compactified k (a,z)) C ∧
                  C ⊆ sphere \ {pole n} ∧ (∀ z ∈ C, ((b,a),z) ∈ R) ∧ fromChart n x ∈ C := by
  obtain ⟨d,P,_,_,hm,_,_,hf⟩ := Speissegger.local_cycle_answer
  refine ⟨d,P,hm,fun k => ?_⟩
  obtain ⟨F,m,W,_,hw,hc⟩ := (hf k).2
  refine ⟨F,m,W,hc,fun l R hr n hn i => ?_⟩
  have hh := (hw n hn i).2 (Fin l → ℝ) R hr
  exact ⟨hh.1,fun b a ho u => hh.2.2.2 b a (sphere_open ho) u⟩

end Independent

#check Speissegger.local_cycle_answer
