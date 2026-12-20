module

public import PeriodPureCup
public import PeriodCech.Small

@[expose] public section

/-! # Endpoint differences and local equality on singular cycles -/

noncomputable section

open Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureDisk
open Filter Function Cycles.Chains Cycles.Transport PureCup PureSurface
variable {X : TopCat.{0}} {n : ℕ}

abbrev atV (σ : Simp X n) (i : Fin (n+1)) := σ (.single i)
theorem vertex (σ : Simp X (n+1)) (i : Fin (n+2)) (j : Fin (n+1)) :
    atV (face σ i) j = atV σ (i.succAbove j) := by
  change σ (Convexity.StdSimplex.map _ _) = _
  rw [Convexity.StdSimplex.map_single]

def delta (a : X → ℂ) : Raw X 1 := fun σ => a (atV σ 1)-a (atV σ 0)
def Pulls (f : Raw X 1) (a : X → ℂ) (U : Set X) := ∀ σ∈within U 1,f σ = delta a σ

theorem change_diff (a : X → ℂ) : delta a=diff (fun σ:Simp X 0=>a (atV σ 0)) := by
  funext σ
  rw [two,vertex,vertex];rfl

theorem coboundary (a : X → ℂ) : Reads (delta a) 0 :=
  (exact_iff _).mpr ⟨_,(change_diff a).symm⟩

theorem path {x y : X} {U : Set X} (h : JoinedIn U x y) :
    ∃ σ∈within U 1, atV σ 0=x ∧ atV σ 1=y := by
  obtain ⟨γ,hγ⟩ := h
  let σ : Simp X 1 := γ.toContinuousMap.comp Convexity.StdSimplex.homeomorphI
  have a : Convexity.StdSimplex.homeomorphI (.single 0)=0 := by ext;simp
  have b : Convexity.StdSimplex.homeomorphI (.single 1)=1 := by ext;simp
  refine ⟨σ,fun _ => hγ _,?_,?_⟩ <;> simp [σ,atV,a,b]

theorem reaches {x : X} {U : Set X} (h : U∈𝓝 x) (hp : PurePotential.BasisAt x) :
    ∀ᶠy in 𝓝 x,∃ σ∈within U 1,atV σ 0=x ∧ atV σ 1=y := by
  obtain ⟨V,hv,t,p⟩ := hp U h
  filter_upwards [hv] with y hy
  exact path ((p.joinedIn x (mem_of_mem_nhds hv) y hy).mono t)

theorem along {A : Type} {f : X → A} (σ : Simp X 1)
    (h : ∀ z,∀ᶠy in 𝓝 (σ z),f y=f (σ z)) : f (atV σ 1)=f (atV σ 0) := by
  have k : IsLocallyConstant (f ∘ σ) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun z => σ.continuous.continuousAt.eventually (h z)
  exact k.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)

theorem unique_small [CompactSpace X] {f g:Raw X n} {x y:V X n} (hf:Reads f x) (hg:Reads g y)
    (h : ∀ z:X,∃ U∈𝓝 z,∀σ∈within U n,f σ=g σ) : x=y := by
  choose U hu e using h
  obtain ⟨s,hs⟩ := CompactSpace.elim_nhds_subcover (fun z => interior (U z))
    (fun z => isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (hu z)))
  let b := Fintype.equivFin ↥s
  let C : Cech.Cover X _ := ⟨fun i => interior (U (b.symm i)),fun _ => isOpen_interior,fun a => by
    have hx : a∈⋃z∈s,interior (U z) := by rw [hs];exact mem_univ _
    obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp hx
    use b ⟨z,hz⟩
    simpa only [Equiv.symm_apply_apply] using hz'⟩
  apply LinearMap.ext
  intro v
  obtain ⟨c,hc,p⟩ := C.small_cycle v
  rw [←hf c v p,←hg c v p]
  refine supported_ext ?_ hc
  rintro σ ⟨i,hi⟩
  rw [extend_atom,extend_atom]
  exact e _ σ (fun t => interior_subset (hi t))

end SharpPeriods.PureDisk
