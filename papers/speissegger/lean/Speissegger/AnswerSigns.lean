module

public import Speissegger.AnswerLeaves
public import Speissegger.Answer.Signs
public import Speissegger.Answer.Reparametrize

/-! # Identification with positively oriented passages in cells of fixed sign -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


variable {X : Space → Space} {W : Set Space} {C : Set (Set Space)} {x y : Space}

theorem nextOriented.next (h : nextOriented X W C x y) (hc : Sections W C)
    (hsg : ∀ H ∈ C, signCell X H) : next X W C x y := by
  obtain ⟨hx,hy,hxy,hx',hy',H,hH,a,b,γ,hi,hγ,hp,hq⟩ := h
  have hs := (hc.2.2.2.1 H hH).1
  obtain ⟨p,q,hl,hr,he⟩ := hγ.limits hi hs (hsg H hH)
  have hxp : x = p := eq_of_nhds_neBot (hp.clusterPt.mono hl).neBot
  have hh := he hq
  rw [← hxp] at hh hl
  have hyq : y = q := (mem_insert_iff.mp hh).resolve_left hxy.symm
  rw [← hyq] at hr
  exact ⟨hx,hy,hxy,H,hH,hγ.passage hi hs (hc.2.1 hx) (hc.2.1 hy) hx' hy' hl hr⟩

theorem nextLeaf.oriented (h : nextLeaf X W C x y) : nextOriented X W C x y := by
  obtain ⟨hx,hy,hxy,hx',hy',H,hH,a,b,γ,hi,hγ,_,_,hp,hq⟩ := h
  refine ⟨hx,hy,hxy,hx',hy',H,hH,a,b,γ,hi,⟨fun _ => 1,continuousOn_const,?_⟩,hp,hq⟩
  intro t ht
  exact ⟨zero_lt_one,by simpa using (hγ t ht).1,(hγ t ht).2⟩

end Speissegger.Question

namespace Speissegger
set_option autoImplicit false

theorem signed_identification : Question.SignedEquivalence := by
  intro X W C hX hC hs
  have h (x y) : Question.nextOriented X W C x y ↔ Question.next X W C x y :=
    ⟨fun h => h.next hC hs,fun h => (h.leaf hX hC).oriented⟩
  refine ⟨h,?_⟩
  ext z
  simp only [Question.orientedGraph,Question.forwardGraph,mem_ofPred_eq,h]

end Speissegger
