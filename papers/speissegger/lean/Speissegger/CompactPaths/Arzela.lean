module

public import Speissegger.LimitQuestion
public import Speissegger.CompactPaths.Join
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! # Uniformly Lipschitz paths have uniformly convergent subsequences -/

@[expose] public section
noncomputable section
open Set Filter Topology BoundedContinuousFunction
namespace Speissegger.CompactPaths
open Question LimitQuestion

set_option autoImplicit false

variable {p : Path} {K : ℝ}

lemma Pace.full (h : Pace p K) :
    ∀ x ∈ I, ∀ y ∈ I, dist (p x) (p y) ≤ K * dist x y := by
  intro x hx y hy
  rcases le_total x y with he | he
  · rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr he),neg_sub]
    exact h _ hx _ hy he
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr he),dist_comm]
  exact h _ hy _ hx he

theorem arzela {S : Set Space} (hs : IsCompact S) {f : ℕ → Path}
    (hK : 0 < K) (hp : ∀ k, Pace (f k) K)
    (hf : ∀ k, ContinuousOn (f k) I) (hh : ∀ k, MapsTo (f k) I S) :
    ∃ (φ : ℕ → ℕ) (p : Path), StrictMono φ ∧ ContinuousOn p I ∧ MapsTo p I S ∧
      TendstoUniformlyOn (f ∘ φ) p atTop I := by
  classical
  let F : ℕ → (I →ᵇ Space) := fun k =>
    mkOfCompact ⟨I.domRestrict (f k),continuousOn_iff_continuous_domRestrict.mp (hf k)⟩
  let A := range F
  have hs' : ∀ g : I →ᵇ Space, ∀ x : I, g ∈ A → g x ∈ S := by
    rintro _ x ⟨k,rfl⟩
    exact hh k x.property
  have he : Equicontinuous ((↑) : A → I → Space) := by
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    refine ⟨ε/K,div_pos hε hK,?_⟩
    rintro y hy ⟨_,k,rfl⟩
    have heq : dist (x:ℝ) (y:ℝ) < ε/K := by rw [dist_comm]; exact hy
    refine ((hp k).full _ x.property _ y.property).trans_lt ?_
    rw [mul_comm]
    exact (lt_div_iff₀ hK).mp heq
  have hcompact := arzela_ascoli S hs A hs' he
  obtain ⟨q,_,φ,hφ,hq⟩ := hcompact.tendsto_subseq (fun k => subset_closure (mem_range_self k))
  let p := fun x => if hx : x ∈ I then q ⟨x,hx⟩ else 0
  have hq' (x : ℝ) (hx : x ∈ I) : p x = q ⟨x,hx⟩ := dite_eq_left hx
  have hc : ContinuousOn p I := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hh' : I.domRestrict p = q := funext fun x => hq' _ x.property
    rw [hh']
    exact q.continuous
  have hl : TendstoUniformlyOn (f ∘ φ) p atTop I := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hq ε hε] with k hk x hx
    rw [hq' x hx,dist_comm]
    exact (dist_coe_le_dist (f := F (φ k)) (g := q) (⟨x,hx⟩ : I)).trans_lt hk
  refine ⟨φ,p,hφ,hc,?_,hl⟩
  intro x hx
  exact hs.isClosed.mem_of_tendsto (hl.tendsto_at hx) (Eventually.of_forall fun k => hh (φ k) hx)

end Speissegger.CompactPaths
