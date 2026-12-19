module

public import PeriodCovariant.Relations
public import PeriodCovariant.Comparison

@[expose] public section

/-! # The smallest connection-stable module containing a class -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant

open Concrete Schemes
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  {s : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood s W)
variable {M : Type} [AddCommGroup M] [Module K M]
    (D : Derivation ℂ K K → M → M)

namespace Orbit

variable (z : M)

def word : List (Derivation ℂ K K) → M
  | [] => z
  | τ::l => D τ (word l)

def cyclic := Submodule.span K (range (word D z))

omit [Algebra.FiniteType ℂ K] in
theorem contains : z ∈ cyclic D z := Submodule.subset_span ⟨[],rfl⟩

omit [Algebra.FiniteType ℂ K] in
theorem maps (h : Leibniz D) (τ : Derivation ℂ K K) :
    MapsTo (D τ) (cyclic D z) (cyclic D z) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨l,rfl⟩ := hx
    exact Submodule.subset_span ⟨τ::l,rfl⟩
  | zero => rw [show D τ 0 = 0 from map_zero (h.linear τ)]; exact (cyclic D z).zero_mem
  | add x y _ _ hx hy => rw [h.add]; exact (cyclic D z).add_mem hx hy
  | smul a x hx h' =>
      rw [h.scale]
      exact (cyclic D z).add_mem ((cyclic D z).smul_mem _ hx) ((cyclic D z).smul_mem _ h')

omit [Algebra.FiniteType ℂ K] in
theorem least (Q : Submodule K M) (hz : z ∈ Q) (hQ : ∀ τ, MapsTo (D τ) Q Q) : cyclic D z ≤ Q := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l,rfl⟩
  induction l with
  | nil => exact hz
  | cons τ _ ih => exact hQ τ ih

theorem finite {Q : Submodule K M} (hQ : Q.FG) (h : cyclic D z ≤ Q) :
    (cyclic D z).FG := by
  let _ := Algebra.FiniteType.isNoetherianRing ℂ K
  exact hQ.of_le h

omit [Algebra.FiniteType ℂ K] in
theorem finite_words (h : (cyclic D z).FG) :
    ∃ U : Finset (List (Derivation ℂ K K)), cyclic D z = Submodule.span K (word D z '' ↑U) := by
  obtain ⟨U,hU,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp h
  choose w hw using fun u : U => hU u.property
  refine ⟨Finset.univ.image w,?_⟩
  have eqn : word D z '' ↑(Finset.univ.image w) = (U : Set M) := by
    ext y
    refine ⟨?_,fun hy => ⟨w ⟨y,hy⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),hw _⟩⟩
    rintro ⟨x,hx,rfl⟩
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    rw [hw]
    exact u.property
  rw [eqn]
  exact he

end Orbit


end SharpPeriods.Variation.Covariant


end

/-! ## Equality of analytic scalar germs passes to their covariant derivatives -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant

open Concrete Schemes
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  {s : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood s W)
variable {M : Type} [AddCommGroup M] [Module K M]
    (D : Derivation ℂ K K → M → M)

namespace Orbit

omit [Algebra.FiniteType ℂ K] in
theorem derivatives {F G : Concrete.base K → ℂ}
    {dF dG : Derivation ℂ K K → Concrete.base K → ℂ} (hF : N.Fits F dF) (hG : N.Fits G dG)
    {O : Set (Concrete.base K)} (ho : IsOpen O) (he : EqOn F G (O ∩ N.region))
    (τ : Derivation ℂ K K) : EqOn (dF τ) (dG τ) (O ∩ N.region) := by
  obtain ⟨A,hA,ha⟩ := hF
  obtain ⟨B,hB,hb⟩ := hG
  let Z := {v : ↥N.patch.domain | (N.index.symm v).val ∈ O}
  have hz : IsOpen Z := ho.preimage (continuous_subtype_val.comp N.index.symm.continuous)
  have hopen : IsOpen (Subtype.val '' Z) := N.patch.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hz
  have hab : EqOn A B (Subtype.val '' Z) := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨⟨w,hw⟩,rfl⟩ := N.index.surjective v
    change (N.index.symm (N.index ⟨w,hw⟩)).val ∈ O at hv
    rw [N.index.symm_apply_apply] at hv
    obtain ⟨x,hx,rfl⟩ := hw
    have hc : (N.index ⟨along (principal N.q) x,mem_image_of_mem _ hx⟩).val = read N.patch x :=
      congrArg Subtype.val (coordinates_eq N.q N.patch ⟨x,hx⟩)
    rw [hc,(ha x hx).1,(hb x hx).1]
    exact he ⟨hv,mem_image_of_mem _ hx⟩
  rintro _ ⟨ho',x,hx,rfl⟩
  let a : N.region := ⟨along (principal N.q) x,mem_image_of_mem _ hx⟩
  have hm : read N.patch x ∈ Subtype.val '' Z := by
    refine ⟨N.index a,?_,congrArg Subtype.val (coordinates_eq N.q N.patch ⟨x,hx⟩)⟩
    change (N.index.symm (N.index a)).val ∈ O
    rwa [N.index.symm_apply_apply]
  have h' : A =ᶠ[𝓝 (read N.patch x)] B := Filter.mem_of_superset (hopen.mem_nhds hm) hab
  rw [← (ha x hx).2 τ,← (hb x hx).2 τ,h'.fderiv_eq]

omit [Algebra.FiniteType ℂ K] in
theorem word_of_germ (z : M) {F G : Family K M} (hF : Solves N D F) (hG : Solves N D G)
    (he : ∀ᶠ x in 𝓝 s, F x z = G x z) (w : List (Derivation ℂ K K)) :
    F s (word D z w) = G s (word D z w) := by
  obtain ⟨O,hO,ho,hs⟩ := mem_nhds_iff.mp he
  have h (w : List (Derivation ℂ K K)) :
      EqOn (fun x => F x (word D z w)) (fun x => G x (word D z w)) (O ∩ N.region) := by
    induction w with
    | nil => exact fun _ hx => hO hx.1
    | cons τ w ih => exact derivatives N (hF _) (hG _) ho ih τ
  exact h w ⟨hs,N.mem⟩

end Orbit


end SharpPeriods.Variation.Covariant


end

/-! ## A finite test of equality on the cyclic module -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant

open Concrete Schemes
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  {s : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood s W)
variable {M : Type} [AddCommGroup M] [Module K M]
    (D : Derivation ℂ K K → M → M)

omit [Algebra.FiniteType ℂ K] in
theorem Orbit.test (z : M) (U : Finset (List (Derivation ℂ K K)))
    (Q : Submodule K M) (hQ : Q = Submodule.span K (Orbit.word D z '' ↑U))
    (x : Concrete.base K) (F G : Dual K M x) :
    (∀ w ∈ U, F (Orbit.word D z w) = G (Orbit.word D z w)) ↔ F.domRestrict Q = G.domRestrict Q := by
  refine ⟨fun h => ?_,fun h w hw => ?_⟩
  · have he : Q ≤ (F-G).ker := by
      rw [hQ,Submodule.span_le]
      rintro _ ⟨w,hw,rfl⟩
      exact sub_eq_zero.mpr (h w hw)
    exact LinearMap.ext fun q => sub_eq_zero.mp (he q.property)
  have hm : Orbit.word D z w ∈ Q := hQ.symm ▸ Submodule.subset_span ⟨w,hw,rfl⟩
  exact DFunLike.congr_fun h (⟨_,hm⟩ : Q)


end SharpPeriods.Variation.Covariant


end

/-! ## A finite list of derivative classes determines the scalar period germ -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant.Subsystem

open Concrete Schemes CategoryTheory AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    {A : Regions C f} {p : X ⟶ Schemes.affine K}
    {k : ℕ} (T : Subsystem A p k) (E : Layout (A.covering p).cochains)
    {u v : Concrete.base K} (γ : Path u v) (V : unitInterval → T.carrier → ℂ)

abbrev global (_T : Subsystem A p k) (τ : Derivation ℂ K K) (z : A.Cohomology p k) :=
  (FormalConnection.gauss (A.covering p) k).apply τ z

omit [Algebra.FiniteType ℂ K] [Nontrivial K] in
theorem global_leibniz : Leibniz T.global :=
  ⟨fun τ => ((FormalConnection.gauss (A.covering p) k).apply τ).map_add,
    (FormalConnection.gauss (A.covering p) k).leibniz⟩

variable (z : T.carrier)

def cyclic : Subsystem A p k where
  carrier := Orbit.cyclic T.global z.val
  finite := Orbit.finite T.global z.val T.finite (Orbit.least T.global z.val _ z.property T.stable)
  stable := Orbit.maps T.global z.val T.global_leibniz

def chosen : (T.cyclic z).carrier := ⟨z.val,Orbit.contains T.global z.val⟩

omit [Algebra.FiniteType ℂ K] [Nontrivial K] in
theorem words (w : List (Derivation ℂ K K)) : (Orbit.word T.action z w).val = Orbit.word T.global z.val w := by
  induction w with
  | nil => rfl
  | cons τ _ ih => exact congrArg (T.global τ) ih

def test (U : Finset (List (Derivation ℂ K K))) (x : Concrete.base K) (a b : betti p f x k) :=
  ∀ w ∈ U, A.period p E (Orbit.word T.global z.val w) x a = A.period p E (Orbit.word T.global z.val w) x b

/-- All points and cycles use the same finite list of
derivative classes. -/
theorem finite_test : ∃ U, ∀ x a b, T.test E z U x a b ↔
    (T.cyclic z).restrict E x a = (T.cyclic z).restrict E x b := by
  obtain ⟨U,hU⟩ := Orbit.finite_words T.global z.val (T.cyclic z).finite
  exact ⟨U,fun x a b => Orbit.test T.global z.val U (T.cyclic z).carrier hU x
    (comparison A p E k x a) (comparison A p E k x b)⟩

variable [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
    {x : Concrete.base K} {W : Set (Concrete.base K)} (N : Neighborhood x W)
    (β η : Betti p f k) (hβ : TravelsOn p f k N.region β) (hη : TravelsOn p f k N.region η)

include hβ hη in
theorem germ_iff :
    (∀ᶠ y in 𝓝 x, A.period p E z.val y (β y) = A.period p E z.val y (η y)) ↔
      (T.cyclic z).restrict E x (β x) = (T.cyclic z).restrict E x (η x) := by
  constructor
  · intro he
    obtain ⟨U,hU⟩ := T.finite_test E z
    refine (hU _ _ _).mp fun w _ => ?_
    rw [← T.words z w]
    exact Orbit.word_of_germ N T.action z (T.solves E N β hβ) (T.solves E N η hη) he w
  · intro he
    let S := T.cyclic z
    have hh := unique N S.action _ (S.solves E N β hβ) (S.solves E N η hη) N.mem he
    filter_upwards [N.open_image.mem_nhds N.mem] with y hy
    exact DFunLike.congr_fun (hh y hy) (T.chosen z)


end SharpPeriods.Variation.Covariant.Subsystem


end

/-! ## An intrinsic scalar germ at a scheme point -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Covariant

open Concrete Schemes CategoryTheory AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    (A : Regions C f) (p : X ⟶ Schemes.affine K)
    (E : Layout (A.covering p).cochains) (k : ℕ)
variable (z : A.Cohomology p k) (x : Concrete.base K) (a b : betti p f x k)

/-- Equality of the two period germs near a point. The local
Betti sections extend the given classes. -/
def SameGerm :=
  ∃ (W : Set (Concrete.base K)) (N : Neighborhood x W) (β η : Betti p f k),
    TravelsOn p f k N.region β ∧ TravelsOn p f k N.region η ∧ β x = a ∧ η x = b ∧
    ∀ᶠ y in 𝓝 x, A.period p E z y (β y) = A.period p E z y (η y)

namespace Subsystem

variable {A p k} (T : Subsystem A p k) (c : T.carrier)
    [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]

theorem same_iff (hx : Paths.Suitable p f x) : SameGerm A p E k c.val x a b ↔
    (T.cyclic c).restrict E x a = (T.cyclic c).restrict E x b := by
  refine ⟨fun ⟨W,N,β,η,hβ,hη,ha,hb,hg⟩ => ?_,fun he => ?_⟩
  · rw [← ha,← hb]
    exact (T.germ_iff E c N β η hβ hη).mp hg
  obtain ⟨W,P,hP,⟨N⟩⟩ := hx
  obtain ⟨β,ha,hβ,_⟩ := through p f W P hP (N.inside N.mem) a
  obtain ⟨η,hb,hη,_⟩ := through p f W P hP (N.inside N.mem) b
  have h₁ : TravelsOn p f k N.region β := fun _ _ γ hγ => hβ γ (fun i => N.inside (hγ i))
  have h₂ : TravelsOn p f k N.region η := fun _ _ γ hγ => hη γ (fun i => N.inside (hγ i))
  exact ⟨W,N,β,η,h₁,h₂,ha,hb,(T.germ_iff E c N β η h₁ h₂).mpr (by rwa [ha,hb])⟩

/-- Equality of scalar germs, including equality after any loop,
can be tested on a finite family of iterated derivatives of the
one designated class. The list is independent of the point. -/
theorem finite_germ : ∃ U, ∀ x, Paths.Suitable p f x → ∀ a b,
    SameGerm A p E k c.val x a b ↔ T.test E c U x a b := by
  obtain ⟨U,hU⟩ := T.finite_test E c
  exact ⟨U,fun x hx a b => (T.same_iff E x a b c hx).trans (hU x a b).symm⟩

end Subsystem

end SharpPeriods.Variation.Covariant
