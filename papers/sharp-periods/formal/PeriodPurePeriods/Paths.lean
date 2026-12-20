module

public import PeriodPurePotential
public import PeriodDiscrete.Theorem

@[expose] public section

/-! # From tame edges to arbitrary paths in open complex charts. -/

noncomputable section

open Set Function Filter
open scoped Topology Classical
namespace SharpPeriods.PurePeriods
open AlgebraicBundleSheet
open AlgebraicBundleLine Cycles.Chains
open scoped AffineRings

variable {Y : Type} [TopologicalSpace Y] {m : ℕ} (F : Triangulating.Frame Y m) (U : Set Y)
open Cochains Convexity

theorem tame_point (σ : Simp Y 0) : σ ∈ tame F.map 0 := by
  have h : σ = (Discrete.simplex F.map 0 (σ (.single 0))).val :=
    ContinuousMap.ext (fun _ => congrArg σ (Subsingleton.elim _ _))
  rw [h]
  exact (Discrete.simplex _ _ _).property.2

def value (f : Y → ℝ) : Chain Y 0 →ₗ[ℂ] ℂ := extend fun σ => ↑(f (σ (.single 0)))

theorem value_boundary (f : Y → ℝ) (σ : Simp Y 1) :
    value f (boundary Y 0 (atom σ)) = ↑(f (σ (.single 1))-f (σ (.single 0))) := by
  simp [value,boundary_atom,Fin.sum_univ_two,sign,face,sub_eq_add_neg]

theorem equal_path (hc : Captures F U) (f : Y → ℝ)
    (h : ∀σ : (active F.map U).pick 1,f (σ.val (.single 1))=f (σ.val (.single 0)))
    {x y : Y} (p : JoinedIn U x y) : f y=f x := by
  obtain ⟨g,hg⟩ := p
  let σ : Simp Y 1 := g.toContinuousMap.comp StdSimplex.homeomorphI
  have hw : atom σ∈(ordinary U).space 1 := supported_atom fun _ => hg _
  have ha : boundary Y 0 (atom σ) ∈ (active F.map U).space 0 :=
    fun _ h => ⟨(ordinary U).bound hw h,tame_point _ _⟩
  obtain ⟨c,hc',he⟩ := hc.same.fills 0 _ ha _ hw rfl
  have hz : value f (boundary Y 0 c) = 0 := by
    refine supported_ext (f := (value f).comp (boundary Y 0)) (g:=0) ?_ hc'
    intro τ hτ
    rw [LinearMap.comp_apply,value_boundary,h ⟨τ,hτ⟩,sub_self,Complex.ofReal_zero,LinearMap.zero_apply]
  rw [←he,value_boundary] at hz
  have z : StdSimplex.homeomorphI (.single 0) = 0 := by ext; simp
  have o : StdSimplex.homeomorphI (.single 1) = 1 := by ext; simp
  simpa [σ,z,o,sub_eq_zero] using hz

theorem equal_near (hc : Captures F U) (f : Y → ℝ)
    (h : ∀σ : (active F.map U).pick 1,f (σ.val (.single 1))=f (σ.val (.single 0)))
    {x : Y} (hx : U∈𝓝 x) (hp : PurePotential.BasisAt x) :
    ∀ᶠy in 𝓝 x, f y=f x := by
  obtain ⟨V,hv,j,b⟩ := hp U hx
  filter_upwards [hv] with y hy
  exact equal_path F U hc f h ((b.joinedIn x (mem_of_mem_nhds hv) y hy).mono j)

end SharpPeriods.PurePeriods
