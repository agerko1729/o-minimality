module

public import PeriodBetti.Projection

@[expose] public section

/-! # Uniqueness of actual Betti transport on an arbitrary path -/

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Classical Topology
namespace SharpPeriods.Variation.Paths


open Schemes CategoryTheory AlgebraicGeometry unitInterval

variable {S X Y : Schemes.Space} (p : X ⟶ S) (f : Y ⟶ X)
    [∀ s : Schemes.Point S, IsClosedImmersion s.left] (k : ℕ)
    {s t : Schemes.Point S} (γ : Path s t)


abbrev Products := Retraction.LocalProducts (points p f) γ

variable (h : Products p f γ)

omit [∀ s : Schemes.Point S, IsClosedImmersion s.left] in
include h in
theorem products_map {i j : I} (δ : Path i j) : Products p f (δ.map γ.continuous) := by
  intro t
  obtain ⟨U,P,hP,hU⟩ := h (δ t)
  exact ⟨U,P,hP,δ.continuous.continuousAt hU⟩

include h in
theorem faithful (i : I) {z : Schemes.Point S} (hi : γ i = z) :
    Injective (includeClass p f k γ i hi) :=
  (Retraction.injective (points p f) γ h i hi (Cycles.Transport.singular k)).comp
    (identify p f z k).injective

include h in
theorem travels (a : betti p f s k) : ∃! b, Schemes.Travels p f k γ a b := by
  have hf : Follows p f k γ (fun _ _ _ => True) := by
    intro i
    obtain ⟨U,P,hP,hU⟩ := h i
    refine ⟨_,hU,fun j l δ hδ c _ => ?_⟩
    obtain ⟨d,hd,_⟩ := P.unique_transport (δ.map γ.continuous) hδ hP k (identify p f _ k c)
    refine ⟨(identify p f _ k).symm d,?_,trivial⟩
    simpa only [Schemes.Travels,Equiv.apply_symm_apply] using hd
  obtain ⟨b,hb,_⟩ := continue_path p f k γ _ a hf trivial
  exact ⟨b,hb,fun z hz => faithful p f k γ h 1 γ.target (hz.symm.trans hb)⟩

include h in
theorem segment {i j : I} (δ : Path i j) (c : betti p f (γ i) k) (d : betti p f (γ j) k) :
    Schemes.Travels p f k (δ.map γ.continuous) c d ↔
      includeClass p f k γ i rfl c = includeClass p f k γ j rfl d := by
  refine ⟨identifies (points p f) γ δ,fun he => ?_⟩
  obtain ⟨e,he',_⟩ := travels p f k _ (products_map p f γ h δ) c
  have hh := identifies (points p f) γ δ he'
  have hm : e = d := faithful p f k γ h j rfl (hh.symm.trans he)
  exact hm ▸ he'

include h in
theorem across (i j : I) {u v : Schemes.Point S} (hi : γ i = u) (hj : γ j = v)
    (a : betti p f u k) : ∃! b, includeClass p f k γ i hi a = includeClass p f k γ j hj b := by
  subst u
  subst v
  let _ : LocallyPathConnectedSpace I := Convex.locallyPathConnectedSpace ℝ (convex_Icc _ _)
  let _ : PathConnectedSpace I := PathConnectedSpace.of_locallyPathConnectedSpace
  let δ : Path i j := (PathConnectedSpace.joined i j).somePath
  obtain ⟨c,hc,_⟩ := travels p f k _ (products_map p f γ h δ) a
  have hh := (segment p f k γ h δ a c).mp hc
  exact ⟨c,hh,fun d hd => faithful p f k γ h j rfl (hd.symm.trans hh)⟩


end SharpPeriods.Variation.Paths


end

/-! ## Parallel lifting on actual relative singular homology -/

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Classical Topology
namespace SharpPeriods.Variation.Paths


open Schemes CategoryTheory AlgebraicGeometry unitInterval

variable {S X Y : Schemes.Space} (p : X ⟶ S) (f : Y ⟶ X)
    [∀ s : Schemes.Point S, IsClosedImmersion s.left] (k : ℕ)
    {s t : Schemes.Point S} (γ : Path s t)


variable (h : Products p f γ) (i j : I) {u v : Schemes.Point S} (hi : γ i = u) (hj : γ j = v)

/-- Transport between arbitrary times in the pullback pair. -/
def move (a : betti p f u k) := (across p f k γ h i j hi hj a).choose

theorem move_eq (a : betti p f u k) :
    includeClass p f k γ i hi a = includeClass p f k γ j hj (move p f k γ h i j hi hj a) :=
  (across p f k γ h i j hi hj a).choose_spec.1

theorem move_iff (a : betti p f u k) (b : betti p f v k) :
    b = move p f k γ h i j hi hj a ↔ includeClass p f k γ i hi a = includeClass p f k γ j hj b :=
  ⟨fun e => e.symm ▸ move_eq p f k γ h i j hi hj a,
    (across p f k γ h i j hi hj a).choose_spec.2 b⟩

def includeLinear : betti p f u k →ₗ[ℂ] (Cycles.Transport.singular k).obj ((points p f).pull γ) :=
  ((Cycles.Transport.singular k).map ((points p f).includeAt γ i hi)).hom.comp
    ((Cycles.Transport.singular k).map (pointIso p f u).hom).hom

theorem move_linear (a : betti p f u k) :
    includeLinear p f k γ i hi a = includeLinear p f k γ j hj (move p f k γ h i j hi hj a) :=
  move_eq p f k γ h i j hi hj a

def moving : betti p f u k ≃ₗ[ℂ] betti p f v k where
  toFun := move p f k γ h i j hi hj
  invFun := move p f k γ h j i hj hi
  left_inv a := ((move_iff p f k γ h j i hj hi _ _).mpr (move_eq p f k γ h i j hi hj a).symm).symm
  right_inv b := ((move_iff p f k γ h i j hi hj _ _).mpr (move_eq p f k γ h j i hj hi b).symm).symm
  map_add' a b := by
    apply faithful p f k γ h j hj
    change includeLinear p f k γ j hj _ = includeLinear p f k γ j hj _
    rw [map_add,← move_linear,← move_linear,← move_linear,map_add]
  map_smul' a b := by
    apply faithful p f k γ h j hj
    change includeLinear p f k γ j hj _ = includeLinear p f k γ j hj _
    rw [map_smul,← move_linear,← move_linear,map_smul]
    rfl

/-- The class at any time of the unique parallel lift of the
specified initial class. -/
abbrev lift (a : betti p f s k) := move p f k γ h 0 i γ.source hi a

theorem lift_zero (a : betti p f s k) : lift p f k γ h 0 γ.source a = a :=
  ((move_iff p f k γ h 0 0 γ.source γ.source a a).mpr rfl).symm

theorem lift_travels (a : betti p f s k) : Schemes.Travels p f k γ a (lift p f k γ h 1 γ.target a) :=
  move_eq p f k γ h 0 1 γ.source γ.target a

theorem lift_segment (δ : Path i j) (a : betti p f s k) :
    Schemes.Travels p f k (δ.map γ.continuous) (lift p f k γ h i rfl a) (lift p f k γ h j rfl a) :=
  (segment p f k γ h δ _ _).mpr
    ((move_eq p f k γ h 0 i γ.source rfl a).symm.trans (move_eq p f k γ h 0 j γ.source rfl a))


end SharpPeriods.Variation.Paths
