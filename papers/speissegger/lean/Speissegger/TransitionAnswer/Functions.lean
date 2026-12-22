module

public import Speissegger.TransitionAnswer.Logic

@[expose] public section

/-! # Partial graphs, arbitrary defaults and composition in order -/

noncomputable section
open Set
namespace Speissegger.TransitionQuestion
open Question

set_option autoImplicit false

variable {A : Type} {G : Scalar A}

theorem single_of_charts {E : Type} {R : Set (A × E × E)} {I O : Chart A E}
    (hin : ∀ a u x y, ((a,u),x) ∈ I → ((a,u),y) ∈ I → x = y)
    (hR : ∀ a x y z, (a,x,y) ∈ R → (a,x,z) ∈ R → y = z)
    (hout : ∀ a v w y, ((a,v),y) ∈ O → ((a,w),y) ∈ O → v = w) : Single (scalar R I O) := by
  rintro a u v w ⟨x,y,hx,hy,hv⟩ ⟨p,q,hp,hq,hw⟩
  have he : x = p := hin _ _ _ _ hx hp
  subst p
  have hj : y = q := hR _ _ _ _ hy hq
  subst q
  exact hout _ _ _ _ hv hw

theorem Single.exists_function (h : Single G) (c : ℝ) :
    ∃ f : A × ℝ → ℝ, functionGraph f = completed G c := by
  have ht (p : A × ℝ) : ∃ y, ∀ v, y = v ↔ (p.1,p.2,v) ∈ completed G c := by
    by_cases hx : ∃ v, (p.1,p.2,v) ∈ G
    · obtain ⟨y,hy⟩ := hx
      refine ⟨y,fun v => ⟨fun he => .inl (he ▸ hy),?_⟩⟩
      rintro (hv | ⟨hf,_⟩)
      · exact h _ _ _ _ hy hv
      exact (hf ⟨y,hy⟩).elim
    refine ⟨c,fun v => ⟨fun he => .inr ⟨hx,he.symm⟩,?_⟩⟩
    rintro (hv | ⟨_,he⟩)
    · exact (hx ⟨v,hv⟩).elim
    exact he.symm
  choose f hf using ht
  exact ⟨f,Set.ext fun ⟨a,u,v⟩ => hf (a,u) v⟩

theorem single_composition (Gs : List (Scalar A)) (h : ∀ G ∈ Gs, Single G) : Single (composition Gs) := by
  induction Gs with
  | nil => exact fun _ _ _ _ hv hw => hv.symm.trans hw
  | cons G Gs ih =>
    have hg := h G (List.mem_cons_self ..)
    have hs := ih (fun H hH => h H (List.mem_cons_of_mem _ hH))
    rintro a u v w ⟨x,hx,hv⟩ ⟨y,hy,hw⟩
    have he : x = y := hg a u x y hx hy
    subst y
    exact hs a x v w hv hw

variable [NormedAddCommGroup A] [NormedSpace ℝ A]
  {U : Set (ℝ → ℝ)} {P : Predicates}

theorem Known.complete (h : Known (Question.language U P) G) (c : ℝ) : Known (Question.language U P) (completed G c) := by
  let p := ContinuousLinearMap.id ℝ ((A × ℝ × ℝ) × ℝ)
  have hd := (h.pull ((fst (fst p)).prod ((fst (snd (fst p))).prod (snd p)))).ex
  let q := ContinuousLinearMap.id ℝ (A × ℝ × ℝ)
  exact h.union (hd.compl.inter (Known.constant (snd (snd q)) c))

theorem Known.composed (Gs : List (Scalar A)) (h : ∀ G ∈ Gs, Known (Question.language U P) G) :
    Known (Question.language U P) (composition Gs) := by
  induction Gs with
  | nil =>
    let p := ContinuousLinearMap.id ℝ (A × ℝ × ℝ)
    exact Known.equal (fst (snd p)) (snd (snd p))
  | cons G Gs ih =>
    have hg := h G (List.mem_cons_self ..)
    have hs := ih (fun H hH => h H (List.mem_cons_of_mem _ hH))
    let p := ContinuousLinearMap.id ℝ ((A × ℝ × ℝ) × ℝ)
    let a := fst (fst p)
    let u := fst (snd (fst p))
    let v := snd p
    let w := snd (snd (fst p))
    exact ((hg.pull (a.prod (u.prod v))).inter (hs.pull (a.prod (v.prod w)))).ex

theorem Known.result [FiniteDimensional ℝ A] (h : Known (Question.language U P) G) : Result (Question.language U P) G := by
  refine ⟨h.given,h.coords,fun hs c => ?_⟩
  obtain ⟨f,hf⟩ := hs.exists_function c
  have hk := h.complete c
  rw [← hf] at hk
  exact ⟨f,hf,hk.given,hk.coords⟩

end Speissegger.TransitionQuestion
