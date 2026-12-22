module

public import Speissegger.CycleAnswer.Fields

@[expose] public section

/-! # Physical scalar first returns in the Poincaré compactification -/

noncomputable section
open Set DulacOmin
namespace Speissegger.CycleQuestion
open Question
open FamilyQuestion (names expanded)
open SphereCycles.Sections (wall painted through scalarMap)

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {U : Set (ℝ → ℝ)} {V : A × Space → Space} {n : Space}

def walls (K : SphereCycles.Sections V univ) (n : Space) (i : Fin K.count) :=
  {w : A × Plane | ((w.1,n),w.2) ∈ K.W i}

theorem walls_named (K : SphereCycles.Sections V univ) (n : Space) (i : Fin K.count) :
    Definable sourceAtoms (walls K n i) := by
  let z := DefMap.var (T := sourceAtoms) (X := A × Plane)
  exact ((z.fst.pair (DefMap.const n)).pair z.snd).test (K.named i)

theorem sphere_transition (h : SphereCycles.System V univ) (K : SphereCycles.Sections V univ)
    (hn : n ∈ sphere) (i : Fin K.count) :
    transition V sphere (sphere \ {pole n}) (fromChart n) (walls K n i) = scalarMap K i n := by
  ext ⟨a,u,v⟩
  rw [SphereCycles.Sections.scalar_iff K i h hn]
  constructor
  · rintro ⟨x,y,hx,hy,hu,hv,T,η,⟨hT,hd,hr,hi,hs⟩,h₀,h₁⟩
    exact ⟨x,y,⟨(painted K i hn).mpr hx,(painted K i hn).mpr hy,T,η,⟨hT,hd,hr,hi,hs⟩,h₀,h₁⟩,hu,hv⟩
  rintro ⟨x,y,⟨hx,hy,T,η,h,h₀,h₁⟩,hu,hv⟩
  exact ⟨x,y,(painted K i hn).mp hx,(painted K i hn).mp hy,hu,hv,T,η,
    ⟨h.lt,h.deriv,h.regular,h.inside,h.surface⟩,h₀,h₁⟩

theorem sphere_detects (h : SphereCycles.System V univ) (K : SphereCycles.Sections V univ)
    (hn : n ∈ sphere) (i : Fin K.count) (hr : SphereCycles.Report K i n) :
    Detects (expanded U) V sphere (sphere \ {pole n}) (fromChart n)
      (fun a => chartVelocity n (fun z => V (a,z))) (walls K n i) := by
  simp only [Detects,sphere_transition h K hn i]
  obtain ⟨_,_,_,ht,hu,_,hf,hi,ho⟩ := hr
  refine ⟨names (walls_named K n i),names (SphereCycles.Sections.scalar_named K i h n),?_,hu,?_,?_,?_⟩
  · intro a
    rw [chartVelocity_eq hn]
    exact ht a (mem_univ _)
  · intro a C hC hs
    exact ho _ (mem_univ _) _ hC (fun hp => (hs hp).2 rfl)
  · intro a u
    rw [hf]
    constructor
    · rintro ⟨x,he,hw,C,hc,hp,hx⟩
      exact ⟨x,(painted K i hn).mp hw,he,C,hc,hc.visible hp,hx⟩
    rintro ⟨x,hw,he,C,hc,hp,hx⟩
    exact ⟨x,he,(painted K i hn).mpr hw,C,hc,fun hz => (hp hz).2 rfl,hx⟩
  intro a u
  change Cycles.IsolatedFixed (scalarMap K i n) a u ↔ _
  rw [hi]
  constructor
  · rintro ⟨x,he,hw,C,hc,hp,hx⟩
    exact ⟨x,(painted K i hn).mp hw,he,C,hc,hc.1.visible hp,hx⟩
  rintro ⟨x,hw,he,C,hc,hp,hx⟩
  exact ⟨x,he,(painted K i hn).mpr hw,C,hc,fun hz => (hp hz).2 rfl,hx⟩

theorem spherical (k : ℕ) : Spherical (expanded U) k := by
  have h : SphereCycles.System (compactified k) univ := SphereCycles.poincare_system k
  obtain ⟨F,K,hF,hr,hc⟩ := h.nets
  exact ⟨F,K.count,walls K,hF,fun n hn i => sphere_detects h K (hF hn) i (hr n hn i),
    fun a C hC => hc a (mem_univ _) C hC⟩

end Speissegger.CycleQuestion
