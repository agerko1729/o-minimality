module

public import PeriodBetti.Continuation
public import PeriodBetti.Composition
public import Mathlib.Topology.Homotopy.Path

@[expose] public section

/-! # Local pair triviality along a homotopy square -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant.Square

open Concrete Paths Schemes CategoryTheory AlgebraicGeometry unitInterval

variable {S X Y : Schemes.Space} (p : X ⟶ S) (f : Y ⟶ X)
    [∀ s : Schemes.Point S, IsClosedImmersion s.left] (k : ℕ)
    {s t : Schemes.Point S} (H : I → Path s t) (hc : Continuous (fun z : I × I => H z.1 z.2))

/-- Local products over a parameter space. The neighborhoods
are taken relative to that space. -/
def TrivialOn {A : Type} [TopologicalSpace A] (g : A → Schemes.Point S) :=
  ∀ a, ∃ (W : Set (Schemes.Point S)) (T : Cycles.Transport.Product (points p f) W),
    T.Joint ∧ g ⁻¹' W ∈ 𝓝 a

omit [∀ s : Schemes.Point S, IsClosedImmersion s.left] in
theorem pull {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {g : A → Schemes.Point S}
    (h : TrivialOn p f g) {a : B → A} (ha : Continuous a) : TrivialOn p f (g ∘ a) := by
  intro b
  obtain ⟨W,T,hT,hW⟩ := h (a b)
  exact ⟨W,T,hT,ha.continuousAt hW⟩

def Covered := TrivialOn p f (fun z : I × I => H z.1 z.2)

omit [∀ s : Schemes.Point S, IsClosedImmersion s.left] in
theorem row (h : Covered p f H) (r : I) : Products p f (H r) :=
  pull p f h (show Continuous (fun i : I => (r,i)) from continuous_const.prodMk continuous_id)

def vertical (i : I) {q r : I} (δ : Path q r) : Path (H q i) (H r i) :=
  δ.map (hc.comp (continuous_id.prodMk continuous_const))

variable (h : Covered p f H) (a : betti p f s k)

def value (r i : I) := lift p f k (H r) (row p f H h r) i rfl a

theorem value_at (r i : I) {u : Schemes.Point S} (hi : H r i = u) (β : Betti p f k) :
    value p f k H h a r i = β (H r i) ↔ lift p f k (H r) (row p f H h r) i hi a = β u := by
  subst u
  rfl

theorem row_travels (r : I) {i j : I} (δ : Path i j) :
    Schemes.Travels p f k (δ.map (H r).continuous) (value p f k H h a r i) (value p f k H h a r j) :=
  lift_segment p f k (H r) (row p f H h r) i j δ a

def Related (q i : I) :=
  ∃ W ∈ 𝓝 q, ∀ (r : I) (δ : Path q r), (∀ j, δ j ∈ W) →
    Schemes.Travels p f k (vertical H hc i δ) (value p f k H h a q i) (value p f k H h a r i)

theorem start (q : I) : Related p f k H hc h a q 0 := by
  obtain ⟨W,T,hT,hW⟩ := h (q,0)
  have hs := mem_of_mem_nhds hW
  change H q 0 ∈ W at hs
  rw [(H q).source] at hs
  obtain ⟨β,h₀,hβ,_⟩ := through p f W T hT hs a
  have hh (r : I) : value p f k H h a r 0 = β (H r 0) := by
    rw [value_at p f k H h a r 0 (H r).source,Paths.lift_zero,h₀]
  refine ⟨univ,univ_mem,fun r δ _ => ?_⟩
  rw [hh,hh]
  apply hβ
  intro j
  change H (δ j) 0 ∈ W
  rwa [Path.source]


end SharpPeriods.Variation.Covariant.Square


end

/-! ## Constancy of transport under deformation of the path -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant.Square

open Concrete Paths Schemes CategoryTheory AlgebraicGeometry unitInterval

variable {S X Y : Schemes.Space} (p : X ⟶ S) (f : Y ⟶ X)
    [∀ s : Schemes.Point S, IsClosedImmersion s.left] (k : ℕ)
    {s t : Schemes.Point S} (H : I → Path s t) (hc : Continuous (fun z : I × I => H z.1 z.2))

theorem reference {W : Set (Schemes.Point S)} (P : Cycles.Transport.Product (points p f) W)
    (hP : P.Joint) {β : Betti p f k} (hβ : TravelsOn p f k W β) (γ : Path s t)
    (hγ : ∀ i, γ i ∈ W) {c : betti p f s k} {d : betti p f t k}
    (e : c = β s) (h : Schemes.Travels p f k γ c d) : d = β t := by
  subst c
  have hU : Products p f γ := fun _ => ⟨W,P,hP,Eventually.of_forall hγ⟩
  exact (travels p f k γ hU (β s)).unique h (hβ γ hγ)

variable (h : Covered p f H) (a : betti p f s k)

theorem end_related (q : I) : Related p f k H hc h a q 1 := by
  refine Paths.propagate _ ?_ (start p f k H hc h a q)
  intro i
  obtain ⟨W,T,hT,ht⟩ := h (q,i)
  obtain ⟨U,hU,V,hV,he⟩ := mem_nhds_prod_iff.mp ht
  have rect {x y : I} (hx : x ∈ U) (hy : y ∈ V) : H x y ∈ W := he (a:=(x,y)) ⟨hx,hy⟩
  have hq := mem_of_mem_nhds hU
  refine ⟨V,hV,fun x y hxy ⟨D,hD,hd⟩ => ?_⟩
  refine ⟨D ∩ U,inter_mem hD hU,fun r δ hδ => ?_⟩
  have hr : r ∈ U := δ.target ▸ (hδ 1).2
  obtain ⟨β,h₀,hβ,_⟩ := through p f W T hT (rect hq hxy.source_mem) (value p f k H h a q x)
  have hy : value p f k H h a r x = β (H r x) :=
    reference p f k T hT hβ (vertical H hc x δ) (fun j => rect (hδ j).2 hxy.source_mem) h₀.symm
      (hd r δ (fun j => (hδ j).1))
  have last (u : I) (hu : u ∈ U) (hk : value p f k H h a u x = β (H u x)) :
      value p f k H h a u y = β (H u y) :=
    reference p f k T hT hβ (hxy.somePath.map (H u).continuous)
      (fun j => rect hu (hxy.somePath_mem j)) hk (row_travels p f k H h a u hxy.somePath)
  rw [last q hq h₀.symm,last r hr hy]
  exact hβ (vertical H hc y δ) fun j => rect (hδ j).2 hxy.target_mem

def finish (r : I) := lift p f k (H r) (row p f H h r) 1 (H r).target a

include hc in
theorem constant : IsLocallyConstant (finish p f k H h a) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun q => ?_
  obtain ⟨U,hU,he⟩ := end_related p f k H hc h a q
  obtain ⟨W,T,hT,hW⟩ := h (q,1)
  have ht := mem_of_mem_nhds hW
  change H q 1 ∈ W at ht
  rw [(H q).target] at ht
  obtain ⟨β,h₀,hβ,_⟩ := through p f W T hT ht (finish p f k H h a q)
  filter_upwards [nearby hU] with r hr
  have hu (i : I) : H (hr.somePath i) 1 ∈ W := by rwa [Path.target]
  have hq := (value_at p f k H h a q 1 (H q).target β).mpr h₀.symm
  have hr' := reference p f k T hT hβ (vertical H hc 1 hr.somePath) hu hq
    (he r hr.somePath hr.somePath_mem)
  exact ((value_at p f k H h a r 1 (H r).target β).mp hr').trans h₀


end SharpPeriods.Variation.Covariant.Square


end

/-! ## Homotopy invariance and path composition of actual Betti transport -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant.Square

open Concrete Paths Schemes CategoryTheory AlgebraicGeometry unitInterval

variable {S X Y : Schemes.Space} (p : X ⟶ S) (f : Y ⟶ X)
    [∀ s : Schemes.Point S, IsClosedImmersion s.left] (k : ℕ)
    {s t : Schemes.Point S} (H : I → Path s t) (hc : Continuous (fun z : I × I => H z.1 z.2))

include hc in
theorem invariant (h : Covered p f H) (a : betti p f s k) (b : betti p f t k) :
    Schemes.Travels p f k (H 0) a b ↔ Schemes.Travels p f k (H 1) a b := by
  have he (r : I) : Schemes.Travels p f k (H r) a b ↔ b = finish p f k H h a r :=
    (move_iff p f k (H r) (row p f H h r) 0 1 (H r).source (H r).target a b).symm
  rw [he 0,he 1,(constant p f k H hc h a).eq_const 0]
  rfl

variable {A : Type} [TopologicalSpace A] (g : C(A,Schemes.Point S))
    (h : TrivialOn p f g) {u v w : A}

include h in
theorem homotopic {γ δ : Path u v} (hg : γ.Homotopic δ) (a : betti p f (g u) k) (b : betti p f (g v) k) :
    Schemes.Travels p f k (γ.map g.continuous) a b ↔ Schemes.Travels p f k (δ.map g.continuous) a b := by
  obtain ⟨Q⟩ := hg
  let J := fun i => (Q.eval i).map g.continuous
  have hQ : Continuous (fun z : I × I => Q.eval z.1 z.2) := Q.continuous
  have he := invariant p f k J (g.continuous.comp hQ) (pull p f h hQ) a b
  simpa only [J,Path.Homotopy.eval_zero,Path.Homotopy.eval_one] using he

def transport (γ : Path u v) :=
  moving p f k (γ.map g.continuous) (pull p f h γ.continuous) 0 1
    (γ.map g.continuous).source (γ.map g.continuous).target

theorem transport_iff (γ : Path u v) (a : betti p f (g u) k) (b : betti p f (g v) k) :
    Schemes.Travels p f k (γ.map g.continuous) a b ↔ b = transport p f k g h γ a :=
  (move_iff p f k (γ.map g.continuous) (pull p f h γ.continuous) 0 1 _ _ a b).symm

theorem transport_eq {γ δ : Path u v} (he : γ.Homotopic δ) :
    transport p f k g h γ = transport p f k g h δ := by
  apply LinearEquiv.ext
  intro a
  apply (transport_iff p f k g h δ _ _).mp
  exact (homotopic p f k g h he a _).mp ((transport_iff p f k g h γ _ _).mpr rfl)

theorem transport_trans (γ : Path u v) (δ : Path v w) :
    transport p f k g h (γ.trans δ) = (transport p f k g h γ).trans (transport p f k g h δ) := by
  apply LinearEquiv.ext
  intro a
  symm
  apply (transport_iff p f k g h _ _ _).mp
  rw [Path.map_trans]
  exact Paths.compose p f k _ _ ((transport_iff p f k g h γ _ _).mpr rfl)
    ((transport_iff p f k g h δ _ _).mpr rfl)

theorem transport_refl (u : A) : transport p f k g h (Path.refl u) = LinearEquiv.refl _ _ := by
  obtain ⟨W,T,hT,hw⟩ := h u
  apply LinearEquiv.ext
  intro a
  symm
  apply (transport_iff p f k g h _ _ _).mp
  obtain ⟨β,h₀,hβ,_⟩ := through p f W T hT (show g u ∈ W from (show u ∈ g ⁻¹' W from mem_of_mem_nhds hw)) a
  change Schemes.Travels p f k _ a a
  rw [← h₀]
  exact hβ _ (fun _ => show u ∈ g ⁻¹' W from mem_of_mem_nhds hw)

theorem transport_reverse (γ : Path u v) : transport p f k g h γ.symm = (transport p f k g h γ).symm := by
  apply LinearEquiv.ext
  intro a
  symm
  apply (transport_iff p f k g h _ _ _).mp
  exact Paths.reverse p f k (γ.map g.continuous) ((transport_iff p f k g h γ _ _).mpr
    ((transport p f k g h γ).apply_symm_apply a).symm)


end SharpPeriods.Variation.Covariant.Square
