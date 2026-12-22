module

public import Speissegger.CompactPaths.Circuit
public import Speissegger.CompactPaths.Arzela
public import Speissegger.CompactPaths.Images
public import Speissegger.Limits.Pointwise
public import Speissegger.FamilyAnswer

/-! # Definable oriented limits of spherical circuits -/

@[expose] public section
noncomputable section
open Set Filter Topology Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.LimitQuestion
open Question FamilyQuestion

set_option autoImplicit false

variable {U : Set (ℝ → ℝ)}

theorem ordered {Q : CompactPaths.Profiles} {K : ℝ} {γ : ℕ → Path} {s t : ℕ → ℝ}
    (hK : 0 < K) (hq : ∀ n, Q.Describes K (γ n) (s n) (t n))
    (hc : ∀ n, ContinuousOn (γ n) (Icc (s n) (t n)))
    (hs : ∀ n, MapsTo (γ n) (Icc (s n) (t n)) sphere) :
    OrderedLimit (expanded U) K γ s t := by
  choose g hg hgraph hpace using hq
  let f := fun k => γ k ∘ g k
  have h₁ : ∀ k, ContinuousOn (f k) I := fun k => (hc k).comp (hg k).cont (hg k).maps
  have h₂ : ∀ k, MapsTo (f k) I sphere := fun k _ h => hs k ((hg k).maps h)
  obtain ⟨φ,p,hφ,hp,hmap,hlim⟩ := CompactPaths.arzela Sphere.globe_compact hK hpace h₁ h₂
  have hu : TendstoUniformlyOn (fun k => γ (φ k) ∘ g (φ k)) p atTop I := hlim
  choose v hv using fun n => hgraph (φ n)
  have hd : DefMap sourceAtoms I p :=
    Speissegger.Limits.path_limit source_tests Q.defined hv (fun _ hx => hu.tendsto_at hx)
  refine ⟨g,φ,p,?_,hφ,hp,hmap,names hd.graph,hu,CompactPaths.loop hg hu,?_⟩
  · exact fun k => ⟨⟨(hg k).cont,(hg k).inc,(hg k).start,(hg k).stop⟩,(hpace k).full⟩
  intro F hF hc'
  have he := CompactPaths.image_eq hg hu hφ hp hF hc'
  exact ⟨he,he.symm ▸ names hd.image⟩

theorem circuit_limits {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {V : A × Space → Space} {D : Set (A × Space)} (hV : COne.Spherical.ProjectedData (D.indicator V)) :
    CircuitLimits (expanded U) V D := by
  obtain ⟨Q,K,hK,h⟩ := CompactPaths.parameterize hV
  refine ⟨K,hK,fun a γ s t hc => ?_⟩
  have hk k := h (a k) (γ k) (s k) (t k) (hc k)
  exact ordered hK (fun k => (hk k).1) (fun k => (hk k).2.1) (fun k => (hk k).2.2)

theorem limits (U : Set (ℝ → ℝ)) : Limits (expanded U) := by
  intro A _ _ _ V D hV hr
  exact circuit_limits (COne.Spherical.projected_data Subanalytic.Phase.coverage
    hV.global ⟨hr.1,hr.2.1,hr.2.2⟩)

end Speissegger.LimitQuestion

namespace Speissegger

set_option autoImplicit false

theorem limit_answer : LimitQuestion.Conjecture := by
  obtain ⟨d,hd,hf,hp⟩ := Question.simultaneous
  have hL : Interprets sourceAtoms (FamilyQuestion.expanded (Question.functions d)) :=
    Question.interprets hf (fun _ _ he => he)
  exact ⟨d,Named.allRelations sourceAtoms,hd,hp,Question.minimal hL,FamilyQuestion.families hL,
    LimitQuestion.limits _⟩

end Speissegger
