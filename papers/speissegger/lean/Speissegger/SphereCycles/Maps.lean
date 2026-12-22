module

public import Speissegger.SphereCycles.Pairs

@[expose] public section

/-!
# Physical first returns to the transverse curves

A chart return stops on the next contact with the open transverse
section and excludes the chart pole throughout. The two coordinates
recorded in its graph are abscissas in this stereographic chart.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.SphereCycles
open Sphere

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {B : Set A} {a : A} {n : Space} {x y : Plane}

abbrev Sections (V : A × Space → Space) (B : Set A) :=
  Cycles.Sections (projected B V) (B ×ˢ globe) univ

namespace Sections

variable (K : Sections V B) (i : Fin K.count)

def wall (n : Space) : Set (A × Space) :=
  {w | w.2 ∈ paint n '' sliceAt (K.W i) (w.1,n)}

def through (n : Space) : Set (A × Space) :=
  {w | w.2 ∈ visible n ∧ w ∉ wall K i n}

def scalarMap (n : Space) : Set (A × ℝ × ℝ) :=
  {w | ((w.1,n),w.2) ∈ K.scalar i}

theorem wall_named (n : Space) : Definable sourceAtoms (wall K i n) := by
  let q := DefMap.var (T := sourceAtoms) (X := (A × Space) × Plane)
  exact ((((q.fst.fst.pair (DefMap.const n)).pair q.snd).test (K.named i)).inter
    (Frechet.def_eq (paint_definable (DefMap.const n) q.snd) q.fst.snd)).ex

theorem scalar_named (h : System V B) (n : Space) : Definable sourceAtoms (scalarMap K i n) := by
  let q := DefMap.var (T := sourceAtoms) (X := A × ℝ × ℝ)
  exact ((q.fst.pair (DefMap.const n)).pair q.snd).test
    (K.named_scalar i (h.charts.access (surface_definable h.base) .full))

theorem painted (hn : n ∈ globe) :
    (a,paint n x) ∈ wall K i n ↔ ((a,n),x) ∈ K.W i := by
  refine ⟨?_,fun hx => mem_image_of_mem _ hx⟩
  rintro ⟨p,hp,he⟩
  exact paint_injective hn he ▸ hp

theorem preimage_through (hn : n ∈ globe) (a : A) :
    paint n ⁻¹' sliceAt (through K i n) a = sliceAt (K.insideArc i) (a,n) := by
  ext z
  change (paint n z ∈ visible n ∧ (a,paint n z) ∉ wall K i n) ↔
    (z ∈ univ ∧ ((a,n),z) ∉ K.W i)
  simp only [paint_visible hn z,mem_univ,true_and,painted K i hn]

theorem graph_eq (h : System V B) (hn : n ∈ globe) :
    ((a,n),x,y) ∈ K.graph i ↔ (a,paint n x,paint n y) ∈ Sphere.returns V (wall K i n) (through K i n) := by
  change (_ ∧ _ ∧ Returns.Travel _ _ _ _) ↔ (_ ∧ _ ∧ Travel _ _ _ _)
  constructor
  · rintro ⟨hx,hy,T,γ,hγ,h₀,h₁⟩
    have ha : a ∈ B := (K.inside i hx).1.1
    have hh : Returns.Segment (chartField n (field V a)) (paint n ⁻¹' sliceAt (through K i n) a) γ 0 T := by
      rw [← System.eq ha hn,preimage_through K i hn]
      exact hγ
    exact ⟨(painted K i hn).mpr hx,(painted K i hn).mpr hy,T,_,paint_segment hn (h.tangent a ha) hh,
      congrArg _ h₀,congrArg _ h₁⟩
  rintro ⟨hx,hy,T,γ,hγ,h₀,h₁⟩
  have hx' := (painted K i hn).mp hx
  have hy' := (painted K i hn).mp hy
  have ha : a ∈ B := (K.inside i hx').1.1
  have hv : MapsTo γ (Icc 0 T) (visible n) := by
    rintro t ⟨hl,hr⟩
    rcases hl.eq_or_lt with rfl | hl
    · rw [h₀]; exact paint_visible hn _
    rcases hr.eq_or_lt with rfl | hr
    · rw [h₁]; exact paint_visible hn _
    exact (hγ.inside t ⟨hl,hr⟩).1
  have hp : pole n ∉ γ '' Icc 0 T := by rintro ⟨t,ht,he⟩; exact (hv ht).2 he
  have hh := read_segment hn (h.tangent a ha) hγ hp
  rw [preimage_through K i hn,← System.eq ha hn] at hh
  exact ⟨hx',hy',T,_,hh,(congrArg _ h₀).trans (read_paint hn x),(congrArg _ h₁).trans (read_paint hn y)⟩

theorem graph_named (h : System V B) (hn : n ∈ globe) :
    Definable sourceAtoms (Sphere.returns V (wall K i n) (through K i n)) := by
  let D := {w : A × Plane × Plane | ((w.1,n),w.2) ∈ K.graph i}
  let q := DefMap.var (T := sourceAtoms) (X := A × Plane × Plane)
  have hd : Definable sourceAtoms D := ((q.fst.pair (DefMap.const n)).pair q.snd).test
    (K.named_graph i (h.charts.access (surface_definable h.base) .full))
  let f := fun w : A × Plane × Plane => (w.1,paint n w.2.1,paint n w.2.2)
  have hf : DefMap sourceAtoms univ f :=
    q.fst.pair ((paint_definable (DefMap.const n) q.snd.fst).pair (paint_definable (DefMap.const n) q.snd.snd))
  have he : Sphere.returns V (wall K i n) (through K i n) = f '' D := by
    refine Subset.antisymm ?_ ?_
    · rintro ⟨a,x,y⟩ hh
      obtain ⟨x',_,he⟩ := hh.1
      obtain ⟨y',_,he'⟩ := hh.2.1
      change paint n x' = x at he
      change paint n y' = y at he'
      subst x
      subst y
      exact ⟨(a,x',y'),(graph_eq K i h hn).mpr hh,rfl⟩
    rintro _ ⟨⟨a,x,y⟩,hh,rfl⟩
    exact (graph_eq K i h hn).mp hh
  rw [he]
  exact (hf.restrict hd (subset_univ _)).image

theorem scalar_iff (h : System V B) (hn : n ∈ globe) (u v : ℝ) :
    (a,u,v) ∈ scalarMap K i n ↔ ∃ x y : Plane,
      (a,paint n x,paint n y) ∈ Sphere.returns V (wall K i n) (through K i n) ∧ x.1 = u ∧ y.1 = v := by
  change ((a,n),u,v) ∈ K.scalar i ↔ _
  simp only [Cycles.Sections.scalar_iff,graph_eq K i h hn]

end Sections
end Speissegger.SphereCycles
