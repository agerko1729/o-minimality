module

public import PeriodPathCocycles.Union

@[expose] public section

/-!
# Using contractible charts on a subspace
-/

noncomputable section

namespace SharpPeriods.PathCocycles

open Set Function Convexity unitInterval Cycles.Chains
set_option autoImplicit false

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup G]


def incl (s : Set X) : C(s,X) := ⟨Subtype.val,continuous_subtype_val⟩

theorem exact_iff (s : Set X) (u : Arc X → G) :
    Exact s u ↔ ∃ v,Primitive (fun p => u ((incl s).comp p)) v := by
  classical
  constructor
  · rintro ⟨v,h⟩
    exact ⟨fun x => v x.val,fun p => h _ (fun t => (p t).property)⟩
  rintro ⟨v,hv⟩
  refine ⟨fun x => if h : x∈s then v ⟨x,h⟩ else 0,fun p hp => ?_⟩
  dsimp only
  rw [dite_eq_left (hp 0),dite_eq_left (hp 1)]
  let q : Arc s := ⟨fun t => ⟨p t,hp t⟩,p.continuous.subtype_mk _⟩
  exact hv q

theorem Closed.chart {u : Arc X → G} (h : Closed u) (s : Set X) [ContractibleSpace Y]
    (f : C(Y,X)) (g : C(s,Y)) (e : ∀ x : s,f (g x)=x.val) : Exact s u := by
  obtain ⟨v,hv⟩ := (h.pull f).contractible
  apply (exact_iff _ _).mpr
  refine ⟨fun x => v (g x),fun p => ?_⟩
  have a : (incl s).comp p=f.comp (g.comp p) := ContinuousMap.ext fun t => (e (p t)).symm
  exact (congrArg u a).trans (hv (g.comp p))

theorem simplex_contractible (n : ℕ) : ContractibleSpace (Delta n) := by
  let y : Delta n := .single 0
  let f : C(I×Delta n,Delta n) := ⟨fun p => line p.1 y p.2,
    (Segments.continuous (X:=Delta n)).comp (f:=fun p : I×Delta n => (p.1,y,p.2))
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩
  let h : (ContinuousMap.const _ y).Homotopy (.id _) :=
    { toContinuousMap := f, map_zero_left := fun x => line_zero y x, map_one_left := fun x => line_one y x }
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨y,⟨h.symm⟩⟩


end SharpPeriods.PathCocycles
