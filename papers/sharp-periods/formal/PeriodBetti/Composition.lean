module

public import PeriodBetti.Path

@[expose] public section

/-! # Maps of path pullbacks respecting endpoints -/

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Classical Topology
namespace SharpPeriods.Variation.Paths.Map


open Cycles.Transport CategoryTheory unitInterval

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (B : Bundle S X)
    {a b u v : S} (γ : Path a b) (δ : Path u v)
    (f : C(I,I)) (h : ∀ i, γ (f i) = δ i)

def track : B.pull δ ⟶ B.pull γ :=
  ofMap ⟨fun z => ⟨(f z.val.1,z.val.2),(congrArg (fun t => z.val.2 ∈ B.locus t) (h _)).mpr z.2⟩,
    ((f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
    (fun z hz => (congrArg (fun t => z.val.2 ∈ B.boundary t) (h _)).mpr hz)

theorem at_point (i j : I) (he : f i = j) {s : S} (hi : δ i = s) (hj : γ j = s) :
    B.includeAt δ i hi ≫ track B γ δ f h = B.includeAt γ j hj := by
  subst j
  apply pair_ext
  ext x
  rfl

include h in
theorem moved {k : ℕ} (i j : I) (hi : f 0 = i) (hj : f 1 = j) (hu : γ i = u) (hv : γ j = v)
    {c : (singular k).obj (B.fiber u)} {d : (singular k).obj (B.fiber v)}
    (hh : B.Travels δ (singular k) c d) :
    (singular k).map (B.includeAt γ i hu) c = (singular k).map (B.includeAt γ j hv) d := by
  rw [← at_point B γ δ f h 0 i hi δ.source hu,← at_point B γ δ f h 1 j hj δ.target hv,
    Functor.map_comp,Functor.map_comp]
  exact congrArg ((singular k).map (track B γ δ f h)) hh


end SharpPeriods.Variation.Paths.Map


end

/-! ## Composition of transports along adjacent paths -/

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Classical Topology
namespace SharpPeriods.Variation.Paths.Map


open Cycles.Transport CategoryTheory unitInterval

def early : C(I,I) where
  toFun i := ⟨i.val/2,by constructor <;> linarith only [i.property.1,i.property.2]⟩
  continuous_toFun := by fun_prop

def late : C(I,I) where
  toFun i := ⟨(i.val+1)/2,by constructor <;> linarith only [i.property.1,i.property.2]⟩
  continuous_toFun := by fun_prop

theorem first : early 0 = 0 := by ext; norm_num [early]
theorem middle : late 0 = early 1 := by ext; norm_num [early,late]
theorem last : late 1 = 1 := by ext; norm_num [late]

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (B : Bundle S X)
    {a b c : S} (γ : Path a b) (δ : Path b c)

theorem trans_early (i : I) : γ.trans δ (early i) = γ i := by
  have hi : (early i).val ≤ 1/2 := by change i.val/2 ≤ _; linarith only [i.property.2]
  rw [Path.trans_apply,dite_eq_left hi]
  apply congrArg γ
  ext
  change 2*(i.val/2) = i.val
  ring

theorem trans_late (i : I) : γ.trans δ (late i) = δ i := by
  by_cases h : i = 0
  · rw [h,middle,trans_early,γ.target,δ.source]
  have hi : ¬(late i).val ≤ 1/2 := by
    intro hi
    change (i.val+1)/2 ≤ 1/2 at hi
    apply h
    ext
    change i.val = 0
    linarith only [hi,i.property.1]
  rw [Path.trans_apply,dite_eq_right hi]
  apply congrArg δ
  ext
  change 2*((i.val+1)/2)-1 = i.val
  ring

theorem compose {k : ℕ} {x : (singular k).obj (B.fiber a)} {y : (singular k).obj (B.fiber b)}
    {z : (singular k).obj (B.fiber c)} (h : B.Travels γ (singular k) x y)
    (h' : B.Travels δ (singular k) y z) : B.Travels (γ.trans δ) (singular k) x z := by
  have hm := (trans_early γ δ 1).trans γ.target
  exact (moved B (γ.trans δ) γ early (trans_early γ δ) 0 (early 1) first rfl (γ.trans δ).source hm h).trans
    (moved B (γ.trans δ) δ late (trans_late γ δ) (early 1) 1 middle last hm (γ.trans δ).target h')

theorem reverse {k : ℕ} {x : (singular k).obj (B.fiber a)} {y : (singular k).obj (B.fiber b)}
    (h : B.Travels γ (singular k) x y) : B.Travels γ.symm (singular k) y x := by
  let g : C(I,I) := ⟨unitInterval.symm,unitInterval.continuous_symm⟩
  have he : ∀ i, γ.symm (g i) = γ i := fun i => by simp [Path.symm_apply,g]
  exact (moved B γ.symm γ g he 1 0 (by simp [g]) (by simp [g]) γ.symm.target γ.symm.source h).symm


end SharpPeriods.Variation.Paths.Map


end

/-! ## Composition on actual Betti homology -/

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Classical Topology
namespace SharpPeriods.Variation.Paths


open Schemes CategoryTheory AlgebraicGeometry unitInterval

variable {S X Y : Schemes.Space} (p : X ⟶ S) (f : Y ⟶ X)
    [∀ s : Schemes.Point S, IsClosedImmersion s.left] (k : ℕ)
    {s t : Schemes.Point S} (γ : Path s t)


theorem compose {u : Schemes.Point S} (δ : Path t u) {x : betti p f s k} {y : betti p f t k} {z : betti p f u k}
    (h : Schemes.Travels p f k γ x y) (h' : Schemes.Travels p f k δ y z) :
    Schemes.Travels p f k (γ.trans δ) x z := Map.compose (points p f) γ δ h h'

theorem reverse {x : betti p f s k} {y : betti p f t k} (h : Schemes.Travels p f k γ x y) :
    Schemes.Travels p f k γ.symm y x := Map.reverse (points p f) γ h

theorem fixed {M : Type} [TopologicalSpace M] {x y z : M} (γ : Path x y) (δ : Path y z)
    {L : Type} (l : M → L) (hγ : ∀ i, l (γ i) = l x) (hδ : ∀ i, l (δ i) = l y) :
    ∀ i, l (γ.trans δ i) = l x := by
  have he : l y = l x := γ.target ▸ hγ 1
  intro i
  have hi := mem_range_self (f := γ.trans δ) i
  rw [Path.trans_range] at hi
  rcases hi with ⟨j,hj⟩|⟨j,hj⟩
  · exact hj ▸ hγ j
  exact hj ▸ (hδ j).trans he


end SharpPeriods.Variation.Paths
