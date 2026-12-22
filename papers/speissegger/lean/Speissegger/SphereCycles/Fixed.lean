module

public import Speissegger.SphereCycles.Maps

@[expose] public section

/-! # Fixed scalar marks in the sphere and intrinsic orbit isolation -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.SphereCycles
open Sphere

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {B : Set A} {a : A} {n : Space} {x : Plane} {u : ℝ} {C : Set Space}

theorem miss_paint {E : Set Plane} (hn : n ∈ globe) : pole n ∉ paint n '' E := by
  rintro ⟨z,_,he⟩
  exact (paint_visible hn z).2 he

theorem read_mem (hn : n ∈ globe) (hx : paint n x ∈ C) : x ∈ read n '' C :=
  ⟨_,hx,read_paint hn _⟩

namespace Sections

variable (K : Sections V B) (i : Fin K.count)

theorem fixed (h : System V B) (hn : n ∈ globe) :
    (a,u,u) ∈ scalarMap K i n ↔ ∃ x : Plane, x.1 = u ∧ (a,paint n x) ∈ wall K i n ∧
      ∃ C, Orbit (field V a) C ∧ pole n ∉ C ∧ paint n x ∈ C := by
  change ((a,n),u,u) ∈ K.scalar i ↔ _
  rw [K.scalar_fixed i (fun p _ => Cycles.represents_global (h.charts.regular p))]
  constructor
  · rintro ⟨x,hx,he,C,hC,_,hc,_⟩
    have ha : a ∈ B := (K.inside i hx).1.1
    rw [System.eq ha hn] at hC
    exact ⟨x,he,(painted K i hn).mpr hx,_,paint_orbit (h.tangent a ha) hn hC,miss_paint hn,mem_image_of_mem _ hc⟩
  rintro ⟨x,he,hx,C,hC,hm,hc⟩
  have hw := (painted K i hn).mp hx
  have ha : a ∈ B := (K.inside i hw).1.1
  have hp := hC.read hn hm
  rw [← System.eq ha hn] at hp
  exact ⟨x,hw,he,_,hp,subset_univ _,read_mem hn hc,read_mem hn hc⟩

theorem selected (h : System V B) (hn : n ∈ globe) :
    ((a,n),x) ∈ K.selected i ↔ (a,paint n x) ∈ wall K i n ∧
      ∃ C, Limit (field V a) C ∧ pole n ∉ C ∧ paint n x ∈ C := by
  constructor
  · rintro ⟨hw,⟨ha,_⟩,C,hC,_,hc,_⟩
    have hl : IsLimitCycle (chartField n (field V a)) C := by
      rw [← System.eq ha hn]; exact hC
    exact ⟨(painted K i hn).mpr hw,_,paint_limit (h.tangent a ha) hn hl,miss_paint hn,mem_image_of_mem _ hc⟩
  rintro ⟨hx,C,hC,hm,hc⟩
  have hw := (painted K i hn).mp hx
  have ha : a ∈ B := (K.inside i hw).1.1
  have hp := hC.read (h.tangent a ha) hn hm
  rw [← System.eq ha hn] at hp
  exact ⟨hw,⟨ha,hn⟩,_,hp,subset_univ _,read_mem hn hc,read_mem hn hc⟩

theorem isolated (h : System V B) (hn : n ∈ globe) :
    Cycles.IsolatedFixed (scalarMap K i n) a u ↔ ∃ x : Plane, x.1 = u ∧ (a,paint n x) ∈ wall K i n ∧
      ∃ C, Limit (field V a) C ∧ pole n ∉ C ∧ paint n x ∈ C := by
  have hs (x : Plane) := K.selected_iff i (a := (a,n)) (x := x) isOpen_univ
    (h.charts.access (surface_definable h.base) .full)
    (fun p _ => Cycles.represents_global (h.charts.regular p))
    (fun p _ => Cycles.unique_global (h.charts.regular p).locallyLipschitz)
  constructor
  · intro hi
    obtain ⟨x,he,hw,_⟩ := (fixed K i h hn).mp hi.1
    subst u
    exact ⟨x,rfl,(selected K i h hn).mp ((hs x).mpr ⟨(painted K i hn).mp hw,hi⟩)⟩
  rintro ⟨x,rfl,hh⟩
  exact ((hs x).mp ((selected K i h hn).mpr hh)).2

theorem one (ha : a ∈ B) (hn : n ∈ globe) (hC : Orbit (field V a) C) (hp : pole n ∉ C) :
    (C ∩ sliceAt (wall K i n) a).Subsingleton := by
  have hh := hC.read hn hp
  rw [← System.eq ha hn] at hh
  have h := K.once (a,n) ⟨ha,hn⟩ _ hh (subset_univ _) i
  rintro x ⟨hx,z,hz,he⟩ y ⟨hy,w,hw,hf⟩
  change paint n z = x at he
  change paint n w = y at hf
  subst x
  subst y
  exact congrArg (paint n) (h ⟨read_mem hn hx,hz⟩ ⟨read_mem hn hy,hw⟩)

theorem hit (ha : a ∈ B) (hn : n ∈ globe) (hC : Orbit (field V a) C) (hp : pole n ∉ C) :
    ∃ i, (C ∩ sliceAt (wall K i n) a).Nonempty := by
  have hh := hC.read hn hp
  rw [← System.eq ha hn] at hh
  obtain ⟨i,_,⟨z,hz,rfl⟩,hw⟩ := K.hits (a,n) ⟨ha,hn⟩ _ hh (subset_univ _)
  exact ⟨i,z,hz,_,hw,paint_read hn (hC.visible hp hz)⟩

end Sections
end Speissegger.SphereCycles
