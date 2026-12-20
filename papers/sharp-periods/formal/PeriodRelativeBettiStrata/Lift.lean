module

public import PeriodRelativeBettiMotion.Polynomial

@[expose] public section

/-!
# Parametric isotopies on fibers of a continuous map
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Strata

open scoped BigOperators

open Set unitInterval
open scoped Classical

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace B]

abbrev Fiber (u : X → Y) (s : Y) := {x // u x = s}

/-- The parameter and time stay fixed. The two directions vary
continuously even as the initial point of the base path varies. -/
structure Isotopy (u : X → Y) (a : B × I → Y) where
  e : ∀ p : B × I, Fiber u (a (p.1,0)) ≃ Fiber u (a p)
  initial : ∀ b x, e (b,0) x = x
  forward : Continuous fun z : {z : (B × I) × X // u z.2 = a (z.1.1,0)} =>
    (e z.1.1 ⟨z.1.2,z.2⟩).1
  reverse : Continuous fun z : {z : (B × I) × X // u z.2 = a z.1} =>
    ((e z.1.1).symm ⟨z.1.2,z.2⟩).1

namespace Isotopy

variable {u : X → Y} {a : B × I → Y} (F : Isotopy u a)
  {Z : Type} [TopologicalSpace Z] {v : Z → B × I} {f : Z → X}

theorem go (hv : Continuous v) (hf : Continuous f) (h : ∀ z, u (f z) = a ((v z).1,0)) :
    Continuous fun z => (F.e (v z) ⟨f z,h z⟩).1 :=
  F.forward.comp ((hv.prodMk hf).subtype_mk h)

theorem back (hv : Continuous v) (hf : Continuous f) (h : ∀ z, u (f z) = a (v z)) :
    Continuous fun z => ((F.e (v z)).symm ⟨f z,h z⟩).1 :=
  F.reverse.comp ((hv.prodMk hf).subtype_mk h)

variable {E : Type} [TopologicalSpace E] (q : X → E) (G : Motion.Action (B × I) E)

def image (u : X → Y) (s : Y) := {z | ∃ x, u x = s ∧ q x = z}

/-- Restriction of an ambient isotopy to embedded fibers. -/
theorem restrict (hc : Continuous q) (hj : Function.Injective q)
    (hr : ∀ (W : Type) [TopologicalSpace W] (g : W → X), Continuous (q ∘ g) → Continuous g)
    (h₀ : ∀ b, G.e (b,0) = Equiv.refl _)
    (hm : ∀ p z, z ∈ image q u (a (p.1,0)) ↔ G.e p z ∈ image q u (a p)) :
    ∃ H : Isotopy u a, ∀ p x, q (H.e p x).1 = G.e p (q x.1) := by
  choose r hr₁ hr₂ using fun p (x : Fiber u (a (p.1,0))) => (hm p (q x.1)).mp ⟨x.1,x.2,rfl⟩
  let m (p) (x : Fiber u (a (p.1,0))) : Fiber u (a p) := ⟨r p x,hr₁ p x⟩
  have bij (p) : Function.Bijective (m p) := by
    constructor
    · intro x y he
      exact Subtype.ext (hj ((G.e p).injective ((hr₂ p x).symm.trans
        ((congrArg (fun v => q v.val) he).trans (hr₂ p y)))))
    intro y
    obtain ⟨x,hx,he⟩ := (hm p ((G.e p).symm (q y.1))).mpr ⟨y.1,y.2,((G.e p).apply_symm_apply _).symm⟩
    refine ⟨⟨x,hx⟩,Subtype.ext (hj ((hr₂ p ⟨x,hx⟩).trans ?_))⟩
    rw [he,Equiv.apply_symm_apply]
  let e (p) := Equiv.ofBijective (m p) (bij p)
  have fw (p) (x) : q (e p x).1 = G.e p (q x.1) := hr₂ p x
  have rv (p) (x) : q ((e p).symm x).1 = (G.e p).symm (q x.1) := by
    apply (G.e p).injective
    rw [← fw,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  refine ⟨⟨e,?_,?_,?_⟩,fw⟩
  · intro b x
    apply Subtype.ext
    apply hj
    rw [fw,h₀,Equiv.refl_apply]
  · apply hr
    simp only [Function.comp_def,fw]
    exact G.forward.comp (continuous_subtype_val.fst.prodMk (hc.comp continuous_subtype_val.snd))
  · apply hr
    simp only [Function.comp_def,rv]
    exact G.reverse.comp (continuous_subtype_val.fst.prodMk (hc.comp continuous_subtype_val.snd))

end Isotopy

end SharpPeriods.RelativeBetti.Strata
