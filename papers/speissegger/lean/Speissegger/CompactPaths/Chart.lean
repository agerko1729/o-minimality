module

public import Speissegger.CompactPaths.Profile
public import Speissegger.COne.SmoothRules
public import Speissegger.COne.SphereReturns

/-! # The graphs of monotone chart arcs form one family -/

@[expose] public section
noncomputable section
open Set Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.CompactPaths
open Question COne.Spherical

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space}

abbrev ArcParam (A : Type) := (A × Space) × Plane × Plane
abbrev ChartParam (A : Type) := ℝ × ArcParam A

def tag (i : Bool) : ℝ := if i then 1 else 0

def arcs (V : A × Space → Space) (i : Bool) :=
  Frechet.rays (Sphere.projected univ V) univ univ univ i

def arcGraph (V : A × Space → Space) (i : Bool) : Set (ChartParam A × ℝ × Space) :=
  {w | w.1.1 = tag i ∧ ∃ x,
    ((w.1.2,w.2.1),x) ∈ graphOn (arcs V i ×ˢ I)
      (fun q => Frechet.arc (Sphere.projected univ V) univ i q.1 q.2) ∧
    Sphere.paint w.1.2.1.2 x = w.2.2}

lemma arc_defined (hv : ProjectedData V) (i : Bool) : Definable sourceAtoms (arcGraph V i) := by
  have h := COne.Planar.smooth_rules .full .full hv.monotone hv.regular
  have hg := (h.arc .full (fun _ _ => subset_univ _) i).graph
  let u := DefMap.var (T := sourceAtoms) (X := ChartParam A × ℝ × Space)
  let w := DefMap.var (T := sourceAtoms) (X := (ChartParam A × ℝ × Space) × Plane)
  let v := w.fst.fst.snd
  have h₀ := Frechet.def_eq u.fst.fst (DefMap.const (tag i))
  have h₁ := ((v.pair w.fst.snd.fst).pair w.snd).test hg
  have h₂ := Frechet.def_eq (Sphere.paint_definable v.fst.snd w.snd) w.fst.snd.snd
  exact h₀.inter (h₁.inter h₂).ex

def chartProfiles (hv : ProjectedData V) : Profiles :=
  ⟨ChartParam A,arcGraph V false ∪ arcGraph V true,(arc_defined hv false).union (arc_defined hv true)⟩

lemma chart_iff (hv : ProjectedData V) {i : Bool} {w : ArcParam A} (hw : w ∈ arcs V i)
    {t : ℝ} (ht : t ∈ I) (z : Space) :
    ((tag i,w),t,z) ∈ (chartProfiles hv).graph ↔
      Sphere.paint w.1.2 (Frechet.arc (Sphere.projected univ V) univ i w t) = z := by
  have hh : ((tag i,w),t,z) ∈ arcGraph V i ↔
      Sphere.paint w.1.2 (Frechet.arc (Sphere.projected univ V) univ i w t) = z := by
    constructor
    · rintro ⟨_,x,⟨_,he⟩,hx⟩
      exact (congrArg (Sphere.paint w.1.2) he).trans hx
    exact fun hx => ⟨rfl,_,⟨⟨hw,ht⟩,rfl⟩,hx⟩
  rw [← hh]
  cases i
  · exact ⟨fun h => h.resolve_right (fun k => zero_ne_one k.1),Or.inl⟩
  exact ⟨fun h => h.resolve_left (fun k => one_ne_zero k.1),Or.inr⟩

theorem chart_has (hv : ProjectedData V) {a : A} {n : Space} {η : ℝ → Plane} {γ : Path}
    {s t : ℝ} {i : Bool} (he : ∀ z ∈ Icc s t, Sphere.paint n (η z) = γ z)
    (h : Returns.Segment (fun z => Sphere.projected univ V ((a,n),z)) univ η s t)
    (hi : Frechet.Axis (fun z => Sphere.projected univ V ((a,n),z)) i η s t) :
    ∃ g, Frechet.Change g 0 1 s t ∧ (chartProfiles hv).Has (γ ∘ g) := by
  let w := ((a,n),η s,η t)
  have hw : w ∈ arcs V i :=
    ⟨⟨mem_univ _,mem_univ _,mem_univ _⟩,Frechet.ray_of_segment h hi⟩
  obtain ⟨g,hg,hshape⟩ := COne.Planar.axis_shape hi h
    (fun z (_ : z ∈ univ) hz => hv.regular (a,n) z hz) (fun _ _ => mem_univ _)
  refine ⟨g,hg,(tag i,w),fun x hx z => ?_⟩
  refine (chart_iff hv hw hx z).trans ?_
  have hs : Frechet.arc (Sphere.projected univ V) univ i w x = η (g x) := hshape hx
  rw [hs]
  change Sphere.paint n (η (g x)) = z ↔ γ (g x) = z
  rw [he _ (hg.maps hx)]

end Speissegger.CompactPaths
