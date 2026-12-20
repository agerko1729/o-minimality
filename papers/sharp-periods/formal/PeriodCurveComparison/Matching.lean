module

public import PeriodCurveComparison.Block
public import PeriodCurveComparison.Arithmetic

@[expose] public section

/-!
# Matching analytic primitives on the two slit domains
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

variable {s : Finset ℂ} {r : ℕ}
variable {U : Set ℂ} {A : ℂ → Mat r} {z : ℂ} {y : ℂ → Vector r}
variable {b : ℂ → Vector r}
open Matrix

theorem Nilpotent.hol (h : Nilpotent s A) : Hol A (line s) :=
  fun i j _ hz => ((h.regular i j).diff hz).differentiableWithinAt

theorem Hol.mono {V : Set ℂ} (h : Hol A U) (hv : V ⊆ U) : Hol A V :=
  fun i j => (h i j).mono hv

theorem Rational.on {V : Set ℂ} (h : Rational s b) (hv : V ⊆ line s) : DifferentiableOn ℂ b V :=
  fun _ hz => (h.diff (hv hz)).differentiableWithinAt

theorem Solves.mono {V : Set ℂ} (h : Solves A U b y) (hv : V ⊆ U) : Solves A V b y :=
  fun t ht => h t (hv ht)

theorem agree {x : ℂ → Vector r} (ho : IsOpen U) (h : Hol A U) (g : DifferentiableOn ℂ b U)
    (hx : Solves A U b x) (hy : Solves A U b y) {w : ℂ} (p : JoinedIn U z w) (he : x z = y z) :
    x w = y w := by
  obtain ⟨γ,hγ⟩ := p
  have hs : range γ ⊆ U := by rintro _ ⟨t,rfl⟩; exact hγ t
  have hz : z ∈ range γ := ⟨0,γ.source⟩
  obtain ⟨V,hv,_,hp,⟨F⟩⟩ := local_frame ho (h.block g) (hs hz)
  have hg := F.unique (hv.mem_nhds hp) (ho.mem_nhds (hs hz)) (ho.mem_nhds (hs hz)) hx.augment hy.augment
    (by rw [augment,augment,he])
  have e := ((hx.augment.analytic ho).mono hs).eqOn_of_preconnected_of_eventuallyEq
    ((hy.augment.analytic ho).mono hs) (isPreconnected_range γ.continuous) hz hg
  exact congrArg Fin.tail (e (show w ∈ range γ from ⟨1,γ.target⟩))

/-- Matching at one sample per path component of the overlap
gives a single solution on the whole line. -/
theorem glue {ι : Type} (a : ι → ℂ) {V : Set ℂ} (hu : IsOpen U) (hv : IsOpen V)
    (he : U ∪ V = line s) (ha : ∀ z ∈ U ∩ V, ∃ i, JoinedIn (U ∩ V) (a i) z)
    (h : Hol A (line s)) (hb : Rational s b) {x : ℂ → Vector r}
    (hx : Solves A U b x) (hy : Solves A V b y) (hm : ∀ i, x (a i) = y (a i)) :
    ∃ w, Solves A (line s) b w ∧ EqOn w x U ∧ EqOn w y V := by
  let w := U.piecewise x y
  have h₁ : EqOn w x U := fun t ht => piecewise_eq_of_mem _ _ _ ht
  have h₂ : EqOn w y V := by
    intro z hz
    by_cases e : z ∈ U
    · obtain ⟨i,hi⟩ := ha z ⟨e,hz⟩
      have sub : U ∩ V ⊆ line s := fun _ ht => he ▸ Or.inl ht.1
      exact (h₁ e).trans (agree (hu.inter hv) (h.mono sub) (hb.on sub) (hx.mono inter_subset_left)
        (hy.mono inter_subset_right) hi (hm i))
    · exact piecewise_eq_of_notMem _ _ _ e
  refine ⟨w,fun z hz => ?_,h₁,h₂⟩
  rw [← he] at hz
  rcases hz with hz | hz
  · rw [h₁ hz]
    exact (hx z hz).congr_of_eventuallyEq (h₁.eventuallyEq_of_mem (hu.mem_nhds hz))
  · rw [h₂ hz]
    exact (hy z hz).congr_of_eventuallyEq (h₂.eventuallyEq_of_mem (hv.mem_nhds hz))

end SharpPeriods.CurveComparison
