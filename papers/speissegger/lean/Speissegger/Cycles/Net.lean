module

public import Speissegger.Cycles.Circuit
public import Speissegger.Cycles.Components
public import Speissegger.Frechet.Flow

@[expose] public section

/-!
# A finite family of analytic transversals meeting every periodic orbit

At an abscissa extremum the horizontal velocity vanishes. A vertical
derivative of this velocity gives an open analytic section through
the extremum. An invariant vertical line cannot contain the orbit.
Each section meets the orbit at most once.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns
namespace Speissegger.Cycles
open Frechet

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Set A} {O : Set Plane} {V : A × Plane → Plane}

structure Sections (V : A × Plane → Plane) (B : Set A) (O : Set Plane) where
  count : ℕ
  W : Fin count → Set (A × Plane)
  named : ∀ i, Definable sourceAtoms (W i)
  inside : ∀ i, W i ⊆ B ×ˢ O
  transverse : ∀ i a, a ∈ B → Section (field V a) (sliceAt (W i) a)
  hits : ∀ a ∈ B, ∀ C, IsPeriodicOrbit (field V a) C → C ⊆ O →
    ∃ i, (C ∩ sliceAt (W i) a).Nonempty
  once : ∀ a ∈ B, ∀ C, IsPeriodicOrbit (field V a) C → C ⊆ O →
    ∀ i, (C ∩ sliceAt (W i) a).Subsingleton

def layer (V : A × Plane → Plane) (O : Set Plane) (n : ℕ) : Set (A × Plane) :=
  {w | w.2 ∈ surface (field V w.1) (fun z => Recovery.jet V n (w.1,z)) O}

theorem layer_definable (ho : Definable sourceAtoms O)
    (ha : ∀ a, AnalyticOnNhd ℝ (field V a) univ) (hv : DefMap sourceAtoms univ V) (n : ℕ) :
    Definable sourceAtoms (layer V O n) := by
  let p := DefMap.var (T := sourceAtoms) (X := A × Plane)
  have hh := Recovery.jet_definable ha hv n
  have ht := Recovery.directional_definable hh p.fst p.snd hv
    (fun w => (Recovery.analytic_jet ha n _ _).differentiableAt)
  have hz := (Recovery.jet_definable ha hv (n+1)).test Definable.origin
  exact ((p.snd.test ho).inter (hz.compl.inter (ht.test .origin).compl)).inter (hh.test .origin)

theorem hits_layer (ha : ∀ a, AnalyticOnNhd ℝ (field V a) univ) (hv : DefMap sourceAtoms univ V) :
    ∃ d : ℕ, ∀ a C, IsPeriodicOrbit (field V a) C → C ⊆ O →
      ∃ i : Fin d, (C ∩ sliceAt (layer V O i.val) a).Nonempty := by
  have hb : PlanarBound sourceAtoms := by
    intro X _ _ _ F hF
    exact family_bound source_tests hF
  obtain ⟨d,hd⟩ := Recovery.vertical_dichotomy hb ha hv
  refine ⟨d,fun a C hC hsub => ?_⟩
  have hX : ContDiff ℝ 1 (field V a) :=
    contDiff_iff_contDiffAt.mpr fun z => (ha a z (mem_univ _)).contDiffAt
  obtain ⟨x,hx,hvel⟩ := Geometry.stationary hC (Geometry.axis true)
  change (V (a,x)).1 = 0 at hvel
  have hy : (V (a,x)).2 ≠ 0 := fun h => hC.ne_zero hX hx (Prod.ext hvel h)
  rcases hd a x hvel with hinv | ⟨i,hi,hj⟩
  · obtain ⟨_,_,hc,_⟩ := represents_global hX C hC hsub x hx
    exact (hc.excludes_line (fun z => ha a z (mem_univ _)) hinv).elim
  refine ⟨i,x,hx,⟨hsub hx,hj,?_⟩,hi⟩
  have he : field V a x = (V (a,x)).2 • ((0,1):Plane) := by ext <;> simp [field,hvel]
  change fderiv ℝ (fun z => Recovery.jet V i.val (a,z)) x (field V a x) ≠ 0
  rw [he,map_smul,smul_eq_mul]
  exact mul_ne_zero hy hj

theorem global_sections (hb : Definable sourceAtoms B) (ho : Definable sourceAtoms O) (hop : IsOpen O)
    (ha : ∀ a, AnalyticOnNhd ℝ (field V a) univ) (hv : DefMap sourceAtoms univ V) :
    Nonempty (Sections V B O) := by
  classical
  obtain ⟨d,hd⟩ := hits_layer (O := O) ha hv
  let L (i : Fin d) := layer V O i.val
  have hL (i : Fin d) := layer_definable ho ha hv i.val
  let K (i : Fin d) : Pieces sourceAtoms (L i) := Classical.choice (pieces source_tests (hL i))
  let _ (i : Fin d) := (K i).finite
  let J := Σ i : Fin d, (K i).Index
  let _ : Fintype J := Fintype.ofFinite _
  let e := Fintype.equivFin J
  let W (i : J) := (Prod.fst ⁻¹' B) ∩ saturated (K i.1) i.2
  have hW (i : J) : Definable sourceAtoms (W i) :=
    (DefMap.var.fst.test hb).inter (saturation_definable _ (hL _) _)
  have hsub (i : J) : W i ⊆ B ×ˢ O := by
    rintro ⟨a,x⟩ ⟨ha,hy⟩
    have hz := (saturation_cover (K i.1) a x).mpr ⟨i.2,hy⟩
    exact ⟨ha,hz.1.1⟩
  have hX (a) : ContDiff ℝ 1 (field V a) :=
    contDiff_iff_contDiffAt.mpr fun z => (ha a z (mem_univ _)).contDiffAt
  have hsec (i : J) (a) (hab : a ∈ B) : Section (field V a) (sliceAt (W i) a) := by
    have he : sliceAt (W i) a = sliceAt (saturated (K i.1) i.2) a :=
      Set.ext fun _ => ⟨And.right,And.intro hab⟩
    rw [he]
    rcases saturated_fiber (K i.1) i.2 a with he | ⟨x,hx,he⟩
    · rw [he]; exact Section.empty
    rw [he]
    exact component_section hop (hX a).continuous (Recovery.analytic_jet ha i.1.val a) hx
  refine ⟨⟨_,fun i => W (e.symm i),fun i => hW _,fun i => hsub _,fun i => hsec _,?_,?_⟩⟩
  · intro a hab C hC hsub
    obtain ⟨i,x,hx,hl⟩ := hd a C hC hsub
    obtain ⟨j,hj⟩ := (saturation_cover (K i) a x).mp hl
    refine ⟨e ⟨i,j⟩,x,hx,?_⟩
    rw [e.symm_apply_apply]
    exact ⟨hab,hj⟩
  exact fun a hab _ hC _ i => (hsec (e.symm i) a hab).single (hX a) hC

theorem polynomial_sections {d : ℕ} (hp : PolynomialFamily d V) (hv : DefMap sourceAtoms univ V) :
    Nonempty (Sections V univ univ) :=
  global_sections .full .full isOpen_univ hp.analytic hv

end Speissegger.Cycles
