module

public import PeriodRelativeBettiHyper.Seed

@[expose] public section

/-!
# Continuous completion of the independent next-level choices
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open CategoryTheory hiding Injective
open Schemes Hypercover Function
open scoped Schemes

namespace Coskeleton

variable {N k n : ℕ} (D : Truncated N) (hk : k+1 ≤ N)

theorem prev (hk : k+1 ≤ N) : k ≤ N := (Nat.le_succ k).trans hk

abbrev Added (n : ℕ) :=
  {z : D.Match (prev hk) n × (Arrow (k+1) n → Point (D.X (k+1))) //
    ∀ f, D.faces (prev hk) hk (z.2 f) = act D (prev hk) f z.1}

namespace Added

variable {D hk} (z : Added D hk n) {i j : ℕ}

def high (e : i = k+1) (f : Arrow i n) : Point (D.X i) := by
  subst i
  exact z.1.2 f

def read (hi : i ≤ k+1) (f : Arrow i n) : Point (D.X i) :=
  if h : i ≤ k then D.entry z.1.1.1 h f else z.high (by omega) f

theorem low (hi : i ≤ k) (f : Arrow i n) :
    z.read (hi.trans (Nat.le_succ k)) f = D.entry z.1.1.1 hi f := dite_eq_left hi

theorem top (f : Arrow (k+1) n) : z.read le_rfl f = z.1.2 f := dite_eq_right (Nat.not_succ_le_self k)

theorem compat (hi : i ≤ k+1) (hj : j ≤ k+1) (f : Arrow i j) (g : Arrow j n) (hf : Injective f) :
    z.read hi (g.comp f) = z.read hj g ≫ D.map (hi.trans hk) (hj.trans hk) f := by
  have h : i ≤ j := by simpa using Fintype.card_le_of_injective _ hf
  by_cases h' : j ≤ k
  · rw [z.low (h.trans h'),z.low h']
    exact z.1.1.2 (h.trans h') h' f g
  have e : j = k+1 := by omega
  subst j
  by_cases h'' : i ≤ k
  · rw [z.low h'',z.top]
    exact congrArg (fun t : D.Match (prev hk) (k+1) => D.entry t.1 h'' f) (z.2 g).symm
  have e : i = k+1 := by omega
  subst i
  rw [end_id f hf,D.id',Category.comp_id]
  rfl

def seed : Seed D hk n := ⟨fun hi f _ => z.read hi f,fun hi hj f g hf _ => z.compat hi hj f g hf⟩

theorem continuous {i} (hi : i ≤ k+1) (f : Arrow i n) :
    Continuous (fun z : Added D hk n => z.read hi f) := by
  by_cases h : i ≤ k
  · simp only [low _ h]
    exact (Truncated.continuous_entry h f).comp continuous_subtype_val.fst
  have e : i = k+1 := by omega
  subst i
  simp only [top]
  exact (continuous_apply f).comp continuous_subtype_val.snd

def build : C(Added D hk n,D.Match hk n) :=
  ⟨fun t => t.seed.complete,Seed.continuous_complete _ (fun hi f _ => continuous hi f)⟩

theorem build_restrict : restrict D hk (Nat.le_succ k) (build z) = z.1.1 := by
  apply ext
  intro i hi f hf
  exact (z.seed.read (hi.trans (Nat.le_succ k)) f hf).trans (z.low hi f)

end Added

open Filter
open scoped Topology

/-- From the matching lift at k+1 vertices one gets all
the transition maps of the two adjacent coskeleta. -/
theorem lifts (hc : D.Covers) (n : ℕ) : Lifts (restrict D hk (Nat.le_succ k) (n := n)) := by
  intro x b hx
  let v (z : D.Match (prev hk) n) (u : Arrow (k+1) n) := act D (prev hk) u z
  have hv : Continuous v := continuous_pi fun i => (act D _ i).continuous
  obtain ⟨φ,y,a,hφ,hy,ha,he⟩ := lifts_power (hc k hk) _ _ ((hv.tendsto _).comp hx)
  let z : ℕ → Added D hk n := fun i => ⟨(x (φ i),y i),congrFun (he i)⟩
  let c : Added D hk n := ⟨(b,a),congrFun ha⟩
  have hz : Tendsto z atTop (𝓝 c) :=
    tendsto_subtype_rng.mpr ((hx.comp hφ.tendsto_atTop).prodMk_nhds hy)
  exact ⟨φ,Added.build ∘ z,Added.build c,hφ,(Added.build.continuous.tendsto _).comp hz,
    c.build_restrict,fun i => (z i).build_restrict⟩

end Coskeleton

end SharpPeriods.Hyperdescent
