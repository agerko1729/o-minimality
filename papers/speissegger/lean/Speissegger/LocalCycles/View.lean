module

public import Speissegger.LocalCycles.Named
public import Speissegger.Coordinates

@[expose] public section

/-! # Reading a restriction in a fixed chart -/

noncomputable section
open Set Filter Topology DulacOmin
namespace Speissegger.LocalCycles
open Question
open FamilyQuestion (fibre names expanded)
open CycleQuestion (Orbit LimitCycle Detects IsolatedFixed)

set_option autoImplicit false

variable {A B E : Type} {φ : Plane → E} {M O : Set E}
  {P : Set Plane → Prop} {Q : Set E → Prop}

def Carries (φ : Plane → E) (O : Set E) (P : Set Plane → Prop) (Q : Set E → Prop) :=
  (∀ D, P D → Q (φ '' D)) ∧ (∀ C, Q C → C ⊆ O → ∃ D, P D ∧ φ '' D = C)

theorem Carries.inside (h : Carries φ O P Q) (hi : Function.Injective φ) (hs : ∀ x, φ x ∈ O)
    (H : Set E) (x : Plane) :
    (∃ D, P D ∧ D ⊆ φ ⁻¹' H ∧ x ∈ D) ↔ (∃ C, Q C ∧ C ⊆ O ∧ C ⊆ H ∧ φ x ∈ C) := by
  constructor
  · rintro ⟨D,hD,hd,hx⟩
    exact ⟨φ '' D,h.1 D hD,image_subset_iff.mpr (fun z _ => hs z),
      image_subset_iff.mpr hd,mem_image_of_mem _ hx⟩
  rintro ⟨C,hC,ho,hh,hx⟩
  obtain ⟨D,hD,he⟩ := h.2 C hC ho
  rw [← he] at hh hx
  obtain ⟨z,hz,hzx⟩ := hx
  exact ⟨D,hD,image_subset_iff.mp hh,hi hzx ▸ hz⟩

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : A × E → E} {X : A → Plane → Plane} {W : Set (A × Plane)} {R : Set ((B × A) × E)}

structure View (V : A × E → E) (M O : Set E) (φ : Plane → E) (X : A → Plane → Plane) : Prop where
  field : Cycles.Global (fun w : A × Plane => X w.1 w.2)
  chart : DefMap sourceAtoms univ φ
  continuous : Continuous φ
  injective : Function.Injective φ
  surface : O ⊆ M
  visible : ∀ x, φ x ∈ O
  segment : ∀ a S H x y, passage (fun z => V (a,z)) M O φ S H x y ↔ stays (X a) S (φ ⁻¹' H) x y
  orbit : ∀ a, Carries φ O (Dulac.IsPeriodicOrbit (X a)) (Orbit M (fun z => V (a,z)))
  cycle : ∀ a, Carries φ O (Dulac.IsLimitCycle (X a)) (LimitCycle M (fun z => V (a,z)))

namespace View
variable (h : View V M O φ X)
include h

theorem open_preimage {H : Set E} (ho : OpenOn M H) : IsOpen (φ ⁻¹' H) := by
  obtain ⟨D,hd,he⟩ := ho
  have he' : φ ⁻¹' H = φ ⁻¹' D := by
    ext x
    have hm : φ x ∈ M := h.surface (h.visible x)
    simpa only [mem_inter_iff,hm,true_and,mem_preimage] using Set.ext_iff.mp he (φ x)
  rw [he']
  exact hd.preimage h.continuous

theorem graph_iff (b : B) (a : A) (u v : ℝ) :
    ((b,a),u,v) ∈ graph V M O φ W R ↔ atSection (X a) (fibre W a) (φ ⁻¹' fibre R (b,a)) u v := by
  constructor
  · rintro ⟨x,y,hx,hy,hu,hv,hp⟩
    exact ⟨x,hx,y,hy,hu,hv,(h.segment _ _ _ _ _).mp hp⟩
  rintro ⟨x,hx,y,hy,hu,hv,hp⟩
  exact ⟨x,y,hx,hy,hu,hv,(h.segment _ _ _ _ _).mpr hp⟩

theorem named [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (hw : Definable sourceAtoms W) (hr : Definable sourceAtoms R)
    (ht : ∀ a, Cycles.Section (X a) (fibre W a)) : Definable sourceAtoms (graph V M O φ W R) := by
  let p := DefMap.var (T := sourceAtoms) (X := (B × A) × Plane)
  have hv := h.field.pullback (DefMap.var (X := B × A)).snd
  have hs := (p.fst.snd.pair p.snd).test hw
  have hd := (p.fst.pair (p.snd.map h.chart)).test hr
  convert section_named hv hs hd (fun ba => (ht ba.2).connected) using 1
  exact Set.ext fun ⟨⟨b,a⟩,u,v⟩ => h.graph_iff b a u v

theorem fixed (b : B) (a : A) (u : ℝ) (ht : Cycles.Section (X a) (fibre W a)) :
    ((b,a),u,u) ∈ graph V M O φ W R ↔ ∃ x, (a,x) ∈ W ∧ x.1 = u ∧
      ∃ C, Orbit M (fun z => V (a,z)) C ∧ C ⊆ O ∧ C ⊆ fibre R (b,a) ∧ φ x ∈ C := by
  rw [h.graph_iff,fixed_iff (h.field.regular a) ht]
  have hc (x) := (h.orbit a).inside h.injective h.visible (fibre R (b,a)) x
  simp only [Cycles.periodicWithin,and_self]
  exact exists_congr fun x => and_congr_right fun _ => and_congr_right fun _ => hc x

theorem isolated (b : B) (a : A) (u : ℝ) (ht : Cycles.Section (X a) (fibre W a))
    (ho : OpenOn M (fibre R (b,a))) :
    IsolatedFixed (graph V M O φ W R) (b,a) u ↔ ∃ x, (a,x) ∈ W ∧ x.1 = u ∧
      ∃ C, LimitCycle M (fun z => V (a,z)) C ∧ C ⊆ O ∧ C ⊆ fibre R (b,a) ∧ φ x ∈ C := by
  simp only [IsolatedFixed,h.graph_iff]
  rw [isolated_iff (h.field.analytic a) ht (h.open_preimage ho)]
  have hc (x) := (h.cycle a).inside h.injective h.visible (fibre R (b,a)) x
  exact exists_congr fun x => and_congr_right fun _ => and_congr_right fun _ => hc x

theorem tests {U : Set (ℝ → ℝ)} (hL : Interprets sourceAtoms (expanded U))
    (hd : Detects (expanded U) V M O φ X W) : Tests (expanded U) V M O φ W := by
  intro B _ _ _ R hr
  have hs (a) : Cycles.Section (X a) (fibre W a) := hd.2.2.1 a
  refine ⟨names (h.named (hd.1.given.definable hL) (hr.definable hL) hs),?_,
    fun b a u => h.fixed b a u (hs a),fun b a ho u => h.isolated b a u (hs a) ho⟩
  intro b a u v w hv hw
  have hj (z : ℝ) (hz : ((b,a),u,z) ∈ graph V M O φ W R) : (a,u,z) ∈ CycleQuestion.transition V M O φ W := by
    obtain ⟨x,y,hx,hy,he,hf,T,η,hp,h₀,h₁,_⟩ := hz
    exact ⟨x,y,hx,hy,he,hf,T,η,hp,h₀,h₁⟩
  exact hd.2.2.2.1 a u v w (hj v hv) (hj w hw)

end View
end Speissegger.LocalCycles
