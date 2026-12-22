module

public import Speissegger.Subanalytic.Term.Syntax

/-!
# An algebra of expressions near an ultrafilter

The coarser filter has a basis given by the finite sign tests
of expressions which hold on the chosen ultrafilter.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


namespace Terms

variable (u : Ultrafilter E)

def coarse : Filter E where
  sets := {V | ∃ S, Basic S ∧ S ∈ u ∧ S ⊆ V}
  univ_sets := ⟨univ,.full,univ_mem,Subset.rfl⟩
  sets_of_superset := by
    rintro _ _ ⟨S,hS,hs,h⟩ k
    exact ⟨S,hS,hs,h.trans k⟩
  inter_sets := by
    rintro _ _ ⟨S,hS,hs,h⟩ ⟨T,hT,ht,k⟩
    exact ⟨S∩T,hS.inter hT,inter_mem hs ht,inter_subset_inter h k⟩

def place : Place E where
  u := u
  l := coarse u
  le := by rintro _ ⟨S,_,hs,h⟩; exact mem_of_superset hs h

def Local (f : E → ℝ) : Prop := ∃ g, Expression g ∧ f =ᶠ[coarse u] g

namespace Local
variable {u} {f g : E → ℝ}

lemma basic (hf : Expression f) : Local u f := ⟨f,hf,.rfl⟩

lemma congr (hf : Local u f) (he : f =ᶠ[coarse u] g) : Local u g := by
  obtain ⟨a,ha,hf⟩ := hf
  exact ⟨a,ha,he.symm.trans hf⟩

lemma add (hf : Local u f) (hg : Local u g) : Local u (f+g) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  exact ⟨a+b,ha.add hb,hf.add hg⟩

lemma mul (hf : Local u f) (hg : Local u g) : Local u (f*g) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  exact ⟨a*b,ha.mul hb,hf.mul hg⟩

lemma div (hf : Local u f) (hg : Local u g) : Local u (f/g) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  exact ⟨a/b,ha.div hb,hf.div hg⟩

lemma power (hf : Local u f) (q : ℚ) : Local u (fun x => |f x| ^ (q:ℝ)) := by
  obtain ⟨a,ha,hf⟩ := hf
  exact ⟨_,.power q ha,hf.mono fun _ he => congrArg (fun y : ℝ => |y| ^ (q:ℝ)) he⟩

lemma comp {ι : Type} [Fintype ι] {f : E → ι → ℝ} {a : ι → ℝ} {F : (ι → ℝ) → ℝ}
    (hf : ∀ i, Local u (fun x => f x i)) (ht : Tendsto f (coarse u) (𝓝 a))
    (hF : AnalyticAt ℝ F a) : Local u (F ∘ f) := by
  classical
  choose g hg he using hf
  let v := fun x i => g i x
  have he' : f =ᶠ[coarse u] v := (eventually_all.mpr he).mono fun _ h => funext h
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp hF.eventually_analyticAt
  have ha : AnalyticOnNhd ℝ F (Metric.closedBall a (R/2)) :=
    fun _ hx => h (Metric.closedBall_subset_ball (half_lt_self hR) hx)
  let B := Metric.closedBall a (R/4)
  have hB : B ∈ 𝓝 a := Metric.closedBall_mem_nhds _ (by positivity)
  refine ⟨B.indicator F ∘ v,.box hg (by positivity) (by linarith) ha,?_⟩
  filter_upwards [ht hB, he'] with x hx he
  change F (f x) = B.indicator F (v x)
  rw [← he,indicator_of_mem (show f x ∈ B from hx)]

lemma positive (hf : Local u f) (h : ∀ᶠ x in u, 0 < f x) : ∀ᶠ x in coarse u, 0 < f x := by
  obtain ⟨g,hg,he⟩ := hf
  have hh : ∀ᶠ x in u, 0 < g x := (h.and (he.filter_mono (place u).le)).mono fun _ h => h.2 ▸ h.1
  have hk : ∀ᶠ x in coarse u, 0 < g x := ⟨_,.pos hg,hh,Subset.rfl⟩
  exact (hk.and he).mono fun _ h => h.2.symm ▸ h.1

lemma zero (hf : Local u f) (h : f =ᶠ[u] 0) : f =ᶠ[coarse u] 0 := by
  obtain ⟨g,hg,he⟩ := hf
  have hh := (he.filter_mono (place u).le).symm.trans h
  have hk : g =ᶠ[coarse u] 0 := ⟨_,.zero hg,hh,Subset.rfl⟩
  exact he.trans hk

end Local

def algebra : Algebra (place u) where
  mem := Local u
  const a := Local.basic (.const a)
  congr := Local.congr
  add := Local.add
  mul := Local.mul
  div := Local.div
  power := Local.power
  comp := Local.comp
  positive := Local.positive
  zero := Local.zero

theorem identity : (algebra u).Maps id := fun L => Local.basic (.linear L)

end Terms
end Speissegger.Subanalytic
