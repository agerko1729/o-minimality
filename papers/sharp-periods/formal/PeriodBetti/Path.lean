module

public import PeriodSchemes.Transport
public import PeriodCycles.Travel

@[expose] public section

/-! # Reparametrizing the pair along a path -/

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Classical Topology
namespace SharpPeriods.Variation.Paths

open Cycles.Transport CategoryTheory unitInterval

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (B : Bundle S X)
    {a b : S} (γ : Path a b) {s t : I} (δ : Path s t)

def reparam : B.pull (δ.map γ.continuous) ⟶ B.pull γ :=
  ofMap ⟨fun z => ⟨(δ z.val.1,z.val.2),z.2⟩,
    ((δ.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩ (fun _ h => h)

theorem endpoint (i : I) {j : I} (he : δ i = j) :
    B.includeAt (δ.map γ.continuous) i (congrArg γ he) ≫ reparam B γ δ = B.includeAt γ j rfl := by
  subst j
  apply pair_ext
  ext x
  rfl

theorem identifies {k : ℕ} {c : (singular k).obj (B.fiber (γ s))} {d : (singular k).obj (B.fiber (γ t))}
    (h : B.Travels (δ.map γ.continuous) (singular k) c d) :
    (singular k).map (B.includeAt γ s rfl) c = (singular k).map (B.includeAt γ t rfl) d := by
  rw [← endpoint B γ δ 0 δ.source,← endpoint B γ δ 1 δ.target,Functor.map_comp,Functor.map_comp]
  exact congrArg ((singular k).map (reparam B γ δ)) h

theorem propagate (R : I → Prop) (h : ∀ i : I, ∃ V ∈ 𝓝 i,
    ∀ s t : I, JoinedIn V s t → R s → R t) (hi : R 0) : R 1 := by
  let _ : LocallyPathConnectedSpace I := Convex.locallyPathConnectedSpace ℝ (convex_Icc _ _)
  have hl : IsLocallyConstant R := by
    refine (IsLocallyConstant.iff_eventually_eq R).mpr fun i => ?_
    obtain ⟨V,hV,he⟩ := h i
    obtain ⟨U,hU,ho,hi⟩ := mem_nhds_iff.mp hV
    have h' := (ho.pathComponentIn i).mem_nhds (JoinedIn.refl hi)
    filter_upwards [h'] with j hj
    have hh : JoinedIn V i j := (show JoinedIn U i j from hj).mono hU
    exact propext ⟨he _ _ hh.symm,he _ _ hh⟩
  rw [hl.eq_const 0]
  exact hi

end SharpPeriods.Variation.Paths


end

/-! # From local Betti transport to a transported endpoint -/

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Classical Topology
namespace SharpPeriods.Variation.Paths

open Schemes CategoryTheory AlgebraicGeometry unitInterval

variable {S X Y : Schemes.Space} (p : X ⟶ S) (f : Y ⟶ X)
    [∀ s : Schemes.Point S, IsClosedImmersion s.left] (k : ℕ)
    {s t : Schemes.Point S} (γ : Path s t)

def includeClass (i : I) {z : Schemes.Point S} (hi : γ i = z) (c : betti p f z k) :=
  (Cycles.Transport.singular k).map ((points p f).includeAt γ i hi) (identify p f z k c)

variable (R : ∀ (_ : I) (z : Schemes.Point S), betti p f z k → Prop) (a : betti p f s k)

def reached (i : I) :=
  ∃ b : betti p f (γ i) k, includeClass p f k γ 0 γ.source a = includeClass p f k γ i rfl b ∧ R i (γ i) b

theorem at_time (i : I) {z : Schemes.Point S} (hi : γ i = z) :
    reached p f k γ R a i ↔
      ∃ b : betti p f z k, includeClass p f k γ 0 γ.source a = includeClass p f k γ i hi b ∧ R i z b := by
  subst z
  rfl

def Follows := ∀ i : I, ∃ V ∈ 𝓝 i, ∀ x y : I, ∀ δ : Path x y, (∀ z, δ z ∈ V) →
    ∀ b, R x (γ x) b → ∃ c, Schemes.Travels p f k (δ.map γ.continuous) b c ∧ R y (γ y) c

theorem continue_path (h : Follows p f k γ R) (h₀ : R 0 s a) :
    ∃ b, Schemes.Travels p f k γ a b ∧ R 1 t b := by
  refine (at_time p f k γ R a 1 γ.target).mp (propagate _ ?_ ?_)
  · intro i
    obtain ⟨V,hv,he⟩ := h i
    refine ⟨V,hv,fun x y hxy ⟨b,hb,hb'⟩ => ?_⟩
    obtain ⟨c,hc,hc'⟩ := he x y hxy.somePath hxy.somePath_mem b hb'
    exact ⟨c,hb.trans (identifies (points p f) γ hxy.somePath hc),hc'⟩
  exact (at_time p f k γ R a 0 γ.source).mpr ⟨a,rfl,h₀⟩

end SharpPeriods.Variation.Paths
