module

public import PeriodRelativeBettiStrata.Products

@[expose] public section

/-!
# Restricting a product to invariant embedded subspaces
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Strata

open scoped BigOperators

open Set Topology

namespace Parallel

variable {X Y W B : Type} [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace B]
  {u : X → Y} {g : B → Y} {s : Y} (P : Parallel u g s) (q : W → X) (h : IsEmbedding q)

def entry (t : Y) (x : Fiber (u ∘ q) t) : Fiber u t := ⟨q x.1,x.2⟩

include h in
theorem entry_continuous (t : Y) : Continuous (entry (u := u) q t) :=
  (h.continuous.comp continuous_subtype_val).subtype_mk _

include h in
theorem restrict (hp : P.Keeps (fun x y => x ∈ range q ↔ y ∈ range q)) :
    ∃ H : Parallel (u ∘ q) g s, ∀ b x, entry q _ (H.e b x) = P.e b (entry q _ x) := by
  choose r hr using fun b x => (hp b (entry q s x)).mp ⟨x.1,rfl⟩
  have hq (b) (x) : u (q (r b x)) = g b := (congrArg u (hr b x)).trans (P.e b (entry q s x)).2
  let m (b) (x) : Fiber (u ∘ q) (g b) := ⟨r b x,hq b x⟩
  have hm b x : entry q _ (m b x) = P.e b (entry q _ x) := Subtype.ext (hr b x)
  have hinj (t) : Function.Injective (entry (u := u) q t) :=
    fun _ _ he => Subtype.ext (h.injective (congrArg Subtype.val he))
  have hij (b) : Function.Bijective (m b) := by
    constructor
    · intro x y he
      apply hinj s
      apply (P.e b).injective
      rw [← hm,← hm,he]
    intro y
    let v := (P.e b).symm (entry q _ y)
    have hv : P.e b v = entry q _ y := (P.e b).apply_symm_apply _
    obtain ⟨x,hx⟩ := (hp b v).mpr (by rw [hv];exact ⟨y.1,rfl⟩)
    let z : Fiber (u ∘ q) s := ⟨x,(congrArg u hx).trans v.2⟩
    refine ⟨z,hinj _ ?_⟩
    rw [hm,show entry q _ z = v from Subtype.ext hx,hv]
  let e (b) := Equiv.ofBijective (m b) (hij b)
  have fw b x : entry q _ (e b x) = P.e b (entry q _ x) := hm b x
  have rv b x : entry q _ ((e b).symm x) = (P.e b).symm (entry q _ x) := by
    apply (P.e b).injective
    rw [← fw,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  refine ⟨⟨e,?_,?_⟩,fw⟩
  · apply h.isInducing.continuous_iff.mpr
    change Continuous fun z : B × Fiber (u ∘ q) s => (entry q _ (e z.1 z.2)).1
    simp only [fw]
    exact P.forward.comp (continuous_fst.prodMk ((entry_continuous q h s).comp continuous_snd))
  · apply IsInducing.subtypeVal.continuous_iff.mpr
    apply h.isInducing.continuous_iff.mpr
    change Continuous fun z : Pull (u ∘ q) g => (entry q _ ((e z.1.1).symm ⟨z.1.2,z.2⟩)).1
    simp only [rv]
    let f : Pull (u ∘ q) g → Pull u g := fun z => ⟨(z.1.1,q z.1.2),z.2⟩
    have hf : Continuous f :=
      (continuous_subtype_val.fst.prodMk (h.continuous.comp continuous_subtype_val.snd)).subtype_mk _
    exact continuous_subtype_val.comp (P.reverse.comp hf)

end Parallel

end SharpPeriods.RelativeBetti.Strata
