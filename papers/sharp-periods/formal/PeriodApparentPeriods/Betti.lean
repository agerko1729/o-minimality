module

public import PeriodApparentFrames.Theorem
public import PeriodGeometricDiagram.Continuation
public import PeriodGeometricPeriods.Travel

@[expose] public section

/-!
# Local flat bases of the relative homology system
-/

namespace SharpPeriods.ApparentPeriods

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## Linear transport of genuine relative Betti classes
-/

section gTransport

open scoped Classical Topology AlgebraicGeometry Schemes
open GeometricDiagram (FlatCycles)
open SharpLN.LN
variable {S X : Schemes.Space} [Smooth S.hom] (P : Pair S)

variable {x y : Schemes.Point S} (γ : Path x y)

theorem finite (z : Schemes.Point S) : FiniteDimensional ℂ (P.cycles z) := by
  have := RelativeBetti.finite_fibers P.p P.i P.degree z
  exact RelativeBetti.finite (P.space.pair z) P.degree

def left : P.cycles x →ₗ[ℂ] RelativeBetti.H (P.space.bundle.pull γ) P.degree := P.space.enter P.degree γ 0 γ.source

def right : P.cycles y →ₗ[ℂ] RelativeBetti.H (P.space.bundle.pull γ) P.degree := P.space.enter P.degree γ 1 γ.target

theorem left_injective : Injective (left P γ) := RelativeBetti.Local.faithful P.space P.degree γ P.stable 0 γ.source

theorem right_injective : Injective (right P γ) := RelativeBetti.Local.faithful P.space P.degree γ P.stable 1 γ.target

def send (a : P.cycles x) : P.cycles y := (RelativeBetti.Local.travels P.space P.degree γ P.stable a).choose

theorem same (a : P.cycles x) :
    left P γ a = right P γ (send P γ a) :=
  (RelativeBetti.Local.travels P.space P.degree γ P.stable a).choose_spec.1

def travel : P.cycles x →ₗ[ℂ] P.cycles y where
  toFun := send P γ
  map_add' a b := by
    apply right_injective P γ
    rw [map_add,← same,← same,← same,map_add]
  map_smul' c a := by
    apply right_injective P γ
    rw [map_smul,← same,← same,map_smul,RingHom.id_apply]

theorem travel_iff (a : P.cycles x) (b : P.cycles y) : P.Travels γ a b ↔ travel P γ a = b := by
  change left P γ a = right P γ b ↔ _
  rw [same,(right_injective P γ).eq_iff]
  rfl

def along : P.cycles x ≃ₗ[ℂ] P.cycles y := LinearEquiv.ofBijective (travel P γ) ⟨by
  intro a b he
  apply left_injective P γ
  rw [same,same,show send P γ a = send P γ b from he],by
    intro b
    obtain ⟨a,ha⟩ := RelativeBetti.Local.returns P.space P.degree γ P.stable b
    exact ⟨a,(travel_iff P γ a b).mp ha⟩⟩

end gTransport

/-!
## Local flat bases of the relative homology system
-/

section gBetti

open scoped Classical Topology AlgebraicGeometry Schemes
open GeometricDiagram (FlatCycles)
open SharpLN.LN
variable {S X : Schemes.Space} [Smooth S.hom] (P : Pair S)

abbrev Cycles := ∀ x, P.cycles x
def Flat (O : Set (Schemes.Point S)) (s : Cycles P) :=
  ∀ {x y} (γ : Path x y), (∀ t, γ t ∈ O) → P.Travels γ (s x) (s y)

structure Betti where
  O : Set (Schemes.Point S)
  opened : IsOpen O
  r : ℕ
  family : Space r → Cycles P
  flat : ∀ c, Flat P O (family c)
  basis : ∀ x ∈ O, Space r ≃ₗ[ℂ] P.cycles x
  eqn : ∀ x h c, basis x h c = family c x

theorem betti (x : Schemes.Point S) : ∃ D : Betti P, x ∈ D.O := by
  have := finite P x
  let b := Module.finBasis ℂ (P.cycles x)
  let r := Module.finrank ℂ (P.cycles x)
  have he (i : Fin r) : ∃ (w : Cycles P) (O : Set (Schemes.Point S)), w x = b i ∧ O ∈ 𝓝 x ∧ Flat P O w := by
    obtain ⟨c,O,hc,ho,hx,hh,_⟩ := GeometricDiagram.local_cycles P.space P.degree P.stable
      (RelativeBetti.contracts_scheme S) x (b i)
    exact ⟨c,O,hc,ho.mem_nhds hx,hh⟩
  choose w V hw hv hh using he
  let U := ⋂ i, V i
  have hu : U ∈ 𝓝 x := iInter_mem.mpr hv
  obtain ⟨O,hO,ho,hx⟩ := mem_nhds_iff.mp ((RelativeBetti.contracts_scheme S).joins x U hu)
  let W := fun (c : Space r) (y : Schemes.Point S) => ∑ i, c i • w i y
  have hf (c : Space r) : Flat P U (W c) := by
    intro y z γ hγ
    rw [travel_iff]
    dsimp only [W]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul,(travel_iff ..).mp (hh i γ (fun t => mem_iInter.mp (hγ t) i))]
  have hb (y : Schemes.Point S) (hy : y ∈ O) : ∃ e : Space r ≃ₗ[ℂ] P.cycles y, ∀ c, e c = W c y := by
    obtain ⟨γ,hγ⟩ := hO hy
    refine ⟨b.equivFun.symm.trans (along P γ),fun c => ?_⟩
    have ha : b.equivFun.symm c = W c x := by simp only [Module.Basis.equivFun_symm_apply,W,hw]; rfl
    change travel P γ (b.equivFun.symm c) = _
    rw [ha]
    exact (travel_iff ..).mp (hf c γ hγ)
  choose e he using hb
  exact ⟨⟨O,ho,r,W,fun c _ _ γ hγ => hf c γ (fun t => (hO (hγ t)).target_mem),e,he⟩,hx⟩

theorem Flat.unique {U V : Set (Schemes.Point S)} {u v : Cycles P} {x}
    (hu : Flat P U u) (hv : Flat P V v) (hU : U ∈ 𝓝 x) (hV : V ∈ 𝓝 x) (he : u x = v x) :
    ∀ᶠ y in 𝓝 x, u y = v y := by
  filter_upwards [(RelativeBetti.contracts_scheme S).joins x _ (inter_mem hU hV)] with y hy
  obtain ⟨γ,hγ⟩ := hy
  rw [← (travel_iff ..).mp (hu γ (fun t => (hγ t).1)),he,(travel_iff ..).mp (hv γ (fun t => (hγ t).2))]

end gBetti

end
end SharpPeriods.ApparentPeriods
