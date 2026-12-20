module

public import PeriodPureCompact.Overlap

@[expose] public section

/-! # Compactness of the complex point space via charts of maximal coordinate modulus. -/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry Topology
open scoped Classical
namespace SharpPeriods.PureCompact
open Schemes Koszul SmoothProj
open scoped AffineRings
variable {m : ℕ}

variable {R : Type} [CommRing R] [Algebra ℂ R] (p : Fin m → R) (i j : Fin m)

variable (𝒜 : ℕ → Submodule ℂ R) [GradedRing 𝒜]
  (h : Proj.Standard ℂ p 𝒜)
  (u : ∀i,p i∈𝒜 1) (g : Surjective (MvPolynomial.aeval p : MvPolynomial (Fin m) ℂ →ₐ[ℂ] R))

abbrev σ (k : Fin m) := applyAt (PureProj.enter 𝒜 p h (basic k))

theorem normalized (x : Character (Chart p i)) :
    ∃j, ∃y∈box (coord p j), σ p 𝒜 h j y = σ p 𝒜 h i x := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ
    (fun n => ‖x (coord p i n)‖) ⟨i,Finset.mem_univ _⟩
  have b (j) := hk j (Finset.mem_univ j)
  have c : 0 < ‖x (coord p i k)‖ := by
    have e := b i
    rw [show coord p i i=1 from Proj.frac_self ..,map_one,norm_one] at e
    exact zero_lt_one.trans_le e
  obtain ⟨z,hz⟩ := extension p i k x (norm_pos_iff.mp c)
  let y := z.comp (east p i k)
  refine ⟨k,y,fun j => ?_,?_⟩
  · have a := congrArg z (ratio p i k j)
    rw [map_mul] at a
    change y (coord p k j) * (z.comp (west p i k)) (coord p i k) =
      (z.comp (west p i k)) (coord p i j) at a
    rw [hz] at a
    apply (mul_le_mul_iff_left₀ c).mp
    rw [one_mul,←norm_mul,a]
    exact b j
  rw [←hz]
  change specMap (z.comp _) ≫ _ = specMap (z.comp _) ≫ _
  rw [spec_comp,spec_comp,Category.assoc,Category.assoc]
  unfold west east
  rw [PureProj.restriction,PureProj.restriction]

include u g in
theorem union : (univ : Set (Point (PureProj.space 𝒜))) = ⋃i,σ p 𝒜 h i '' box (coord p i) := by
  refine (eq_univ_of_forall fun x => ?_).symm
  let C := PureProjective.cover p 𝒜 h u g
  obtain ⟨i,hi⟩ := C.covers (origin x)
  have t : x ∈ range (C.chart i).map := by rw [Schemes.Chart.image];exact hi
  obtain ⟨z,rfl⟩ := t
  obtain ⟨j,y,hy,he⟩ := normalized p i 𝒜 h z
  exact Set.mem_iUnion.mpr ⟨j,y,hy,he⟩

include u g in
theorem compact : CompactSpace (Point (PureProj.space 𝒜)) := by
  let r := Proj.standard ℂ p 𝒜 u g
  constructor
  rw [union p 𝒜 r u g]
  exact isCompact_iUnion fun i =>
    (box_compact _ (generated p i)).image (chart_embedding (PureProj.enter 𝒜 p r (basic i))).continuous

theorem subspace {X Y : Space} [CompactSpace (Point Y)] (e : X ⟶ Y) [IsClosedImmersion e.left] :
    CompactSpace (Point X) :=
  ⟨(closed_embedding e).isCompact_preimage isCompact_univ⟩
end SharpPeriods.PureCompact
