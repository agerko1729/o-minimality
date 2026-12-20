module

public import PeriodRelativeBettiRational.Window
public import PeriodRelativeBettiImage.Tubes
public import PeriodCochains.Comparison

@[expose] public section

/-!
# A neighborhood basis with finite integral homology of the inverse-image pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Rational

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped Classical AffineRings Schemes
open Stokes.Description (Described)
open IntegralChains

variable {X Y S : Schemes.Space} (D : Schemes.Chart S) (B : AffineRings.Affine D.ring)

def coord : Schemes.Character D.ring ≃ₜ B.locus ⊥ := by
  have e : AffineRings.V (⊥ : Ideal D.ring) = univ := eq_univ_of_forall fun x =>
    show (⊥ : Ideal D.ring) ≤ RingHom.ker x.toRingHom from bot_le
  exact ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr e.symm)).trans (B.homeo ⊥)

theorem basisChart (s : Schemes.Point S) (hs : s ∈ range D.map)
    (W : Set (Schemes.Point S)) (ho : IsOpen W) (hw : s ∈ W) :
    ∃ U : Set B.Ambient, Described (· ∈ U) ∧ IsOpen (view D B U) ∧ s ∈ view D B U ∧ view D B U ⊆ W := by
  obtain ⟨x,rfl⟩ := hs
  let v := coord D B
  have he : IsOpen ((D.map ∘ v.symm) ⁻¹' W) := ho.preimage (D.embedding.continuous.comp v.symm.continuous)
  have hx : v x ∈ (D.map ∘ v.symm) ⁻¹' W := by simpa using hw
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp he (v x) hx
  refine ⟨Metric.ball (B.store x) r,Cochains.ball _ _ hr,
    D.embedding.isOpenMap _ (Metric.isOpen_ball.preimage B.continuous_store),⟨x,Metric.mem_ball_self hr,rfl⟩,?_⟩
  rintro z ⟨y,hy,rfl⟩
  have := h (show v y ∈ Metric.ball (v x) r from hy)
  simpa using this

theorem finiteOver {A C : TopCat.{0}} (f : C ⟶ A) (V : Opens A) (he : Topology.IsEmbedding f)
    (h₁ : HasFinite (V : Set A)) (h₂ : HasFinite (f ⁻¹' (V : Set A))) (k : ℕ) :
    Module.Finite ℤ (HZ (Image.atOpen (range f) V) k) := by
  let R := range f ∩ (V : Set A)
  have hr : f ⁻¹' R = f ⁻¹' (V : Set A) := by ext;exact and_iff_right (mem_range_self _)
  have hl : Image.sub (range f) V = (Subtype.val : V → _) ⁻¹' R :=
    Set.ext fun x => (and_iff_left x.2).symm
  let b := he.homeomorphOfSubsetRange (show R ⊆ _ from inter_subset_left)
  let c := (Homeomorph.setCongr hl).trans (unnest (show R ⊆ (V : Set A) from inter_subset_right))
  have hh : HasFinite (Image.sub (range f) V) := h₂.homeo ((Homeomorph.setCongr hr.symm).trans (b.trans c.symm))
  exact finite_pair (Image.atOpen (range f) V) h₁ hh k

variable (p : X ⟶ S) (i : Y ⟶ X) [LocallyOfFiniteType X.hom] [CompactSpace X.left]
  [IsClosedImmersion i.left]

abbrev overPair (V : Opens (Image.space S)) := Image.atOpen (range (Image.map i)) (Image.region p V)

theorem finitePair (U : Set B.Ambient) (hu : Described (· ∈ U)) (ho : IsOpen (view D B U)) (k : ℕ) :
    Module.Finite ℤ (HZ (overPair p i ⟨view D B U,ho⟩) k) := by
  let _ := of_closed i
  let _ := compact i
  let V : Opens (Image.space S) := ⟨view D B U,ho⟩
  have hr : Schemes.along i ⁻¹' (above p D B U) = above (i ≫ p) D B U := by
    ext x
    change (x ≫ i) ≫ p ∈ view D B U ↔ x ≫ i ≫ p ∈ view D B U
    rw [Category.assoc]
  have h₂ : HasFinite (Schemes.along i ⁻¹' above p D B U) := hr ▸ finiteAbove (i ≫ p) D B U hu
  exact finiteOver (Image.map i) (Image.region p V) (Schemes.closed_embedding i).isEmbedding
    (finiteAbove p D B U hu) h₂ k

theorem basis [LocallyOfFiniteType S.hom] (s : Image.space S) (W : Opens (Image.space S)) (hw : s ∈ W) :
    ∃ V : Opens (Image.space S), s ∈ V ∧ V ≤ W ∧ ∀ k, Module.Finite ℤ (HZ (overPair p i V) k) := by
  let D := Schemes.Chart.above (Schemes.origin s)
  let B := AffineRings.affine D.ring
  have hs : s ∈ range D.map := D.image.superset (Schemes.Chart.above_mem _)
  obtain ⟨U,hu,ho,hs,hW⟩ := basisChart D B s hs W W.2 hw
  exact ⟨⟨view D B U,ho⟩,hs,hW,finitePair D B p i U hu ho⟩

end SharpPeriods.RelativeBetti.Rational
