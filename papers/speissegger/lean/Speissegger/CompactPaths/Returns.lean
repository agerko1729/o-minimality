module

public import Speissegger.CompactPaths.Stretch
public import Speissegger.CompactPaths.Chart
public import Speissegger.COne.SphereSplit

/-! # Ordered Lipschitz parametrizations of spherical returns -/

@[expose] public section
noncomputable section
open Set Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.CompactPaths
open Question COne.Spherical

set_option autoImplicit false

lemma split_tree {F : Plane → Plane} {η : ℝ → Plane} {k : ℕ} {s t : ℝ}
    (h : Frechet.Split F η k s t) (hst : s < t) :
    Tree (fun u v => ∃ i,Frechet.Axis F i η u v) k s t := by
  induction k generalizing s t with
  | zero => exact h
  | succ k ih =>
    rcases h with h | ⟨r,hr,hl,hh⟩
    · obtain ⟨r,hl,hh⟩ := exists_between hst
      exact ⟨r,⟨hl,hh⟩,ih (h.restrict le_rfl hh.le) hl,ih (h.restrict hl.le le_rfl) hh⟩
    exact ⟨r,hr,ih hl hr.1,ih hh hr.2⟩

lemma reparam {Q : Profiles} {K s t : ℝ} {γ : Path} {f : ℝ → ℝ}
    (hf : Frechet.Change f 0 1 s t) (hq : Q.Describes K (γ ∘ f) 0 1) :
    Q.Describes K γ s t := by
  obtain ⟨g,hg,hu,hp⟩ := hq
  exact ⟨f ∘ g,hg.compose hf,hu,hp⟩

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {W : Set (A × Space)}

theorem spherical_returns (hV : ProjectedData V) (hW : Definable sourceAtoms W) :
    ∃ (Q : Profiles) (K : ℝ), 0 < K ∧
      ∀ (a : A) (H : Set Space) (γ : Path) (u v s t : ℝ),
      IsPreconnected (sliceAt W a) → sliceAt W a ⊆ sphere → Disjoint H (sliceAt W a) →
      Sphere.Segment (fun z => V (a,z)) H γ u v → γ u ∈ sliceAt W a → γ v ∈ sliceAt W a →
      u ≤ s → s < t → t ≤ v → Q.Describes K γ s t := by
  obtain ⟨k,hsplit⟩ := hV.split_return hW
  obtain ⟨Q,K,hK,hQ⟩ := (chartProfiles hV).bounded
  refine ⟨Q.iterate k,2^k*K,by positivity,?_⟩
  intro a H γ u v s t hconn hsurf hdis hγ hu hv hus hst htv
  obtain ⟨n,hn,hpole,hs⟩ := hsplit a H γ u v hconn hsurf hdis hγ hu hv
  let F := fun z => Sphere.projected univ V ((a,n),z)
  let η := Sphere.read n ∘ γ
  have hF : F = Sphere.chartField n (fun z => V (a,z)) :=
    Sphere.projected_eq (mem_univ a) hn
  have hη : Returns.Segment F (Sphere.paint n ⁻¹' H) η u v := by
    rw [hF]
    exact Sphere.read_segment hn (hV.tangent a) hγ hpole
  have he (r) (hr : r ∈ Icc u v) : Sphere.paint n (η r) = γ r :=
    Sphere.paint_read hn ⟨hγ.surface hr,fun hh => hpole ⟨r,hr,hh⟩⟩
  have hdepth : Frechet.Split F η k s t := by rw [hF]; exact hs.restrict hus htv
  refine Profiles.realize (split_tree hdepth hst) hst ?_
  rintro x y hx hxy hy ⟨i,hi⟩
  have hsub : Icc x y ⊆ Icc u v := Icc_subset_Icc (hus.trans hx) (hy.trans htv)
  have hh : Returns.Segment F univ η x y :=
    ⟨hxy,fun r hr => hη.deriv r (hsub hr),fun r hr => hη.regular r (hsub hr),fun _ _ => mem_univ _⟩
  obtain ⟨f,hf,hf'⟩ := chart_has hV (fun r hr => he r (hsub hr)) hh hi
  have hcont : ContinuousOn γ (Icc x y) :=
    fun r hr => (hγ.deriv r (hsub hr)).continuousAt.continuousWithinAt
  exact reparam hf (hQ _ hf' (hcont.comp hf.cont hf.maps) (fun _ hr => hγ.surface (hsub (hf.maps hr))))

end Speissegger.CompactPaths
