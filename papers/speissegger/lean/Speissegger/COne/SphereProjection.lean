module

public import Speissegger.COne.Compatible
public import Speissegger.COne.SphereDomain
public import Speissegger.COne.SphereArithmetic
public import Speissegger.Recovery.SphereSystem

@[expose] public section

/-!
# Moving stereographic projections of partially defined fields

Include every pole as an independent parameter. Off the
sphere of valid frame normals the projected field is zero.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
open Speissegger.Sphere Speissegger.Subanalytic

namespace Speissegger.COne.Spherical

set_option autoImplicit false

variable {A : Type} {V : A × Space → Space} {D : Set (A × Space)}

def admissible (A : Type) := {w : (A × Space) × Plane | w.1.2 ∈ globe}

def bare (V : A × Space → Space) (w : (A × Space) × Plane) :=
  chartField w.1.2 (fun z => V (w.1.1,z)) w.2

theorem projected_mask (V : A × Space → Space) :
    projected univ V = (admissible A).indicator (bare V) := by
  funext ⟨⟨a,n⟩,z⟩
  by_cases hn : n ∈ globe
  · rw [indicator_of_mem (show ((a,n),z) ∈ admissible A from hn)]
    exact congrFun (projected_eq (V := V) (mem_univ a) hn) z
  rw [indicator_of_notMem (show ((a,n),z) ∉ admissible A from hn)]
  exact (fixed_describes (univ ×ˢ globe) (moving V)).2 (a,n) (fun h => hn h.2) z

theorem projected_regular (hV : ∀ a n, n ∈ globe → Regular (chartField n (fun z => V (a,z))))
    (p : A × Space) : Regular (fun z => projected univ V (p,z)) := by
  rcases p with ⟨a,n⟩
  by_cases hn : n ∈ globe
  · rw [projected_eq (mem_univ a) hn]
    exact hV a n hn
  intro z hz
  exact (hz ((fixed_describes (univ ×ˢ globe) (moving V)).2 (a,n) (fun h => hn h.2) z)).elim

theorem RegularDomain.projected (hV : RegularDomain D V) (p : A × Space) :
    Regular (fun z => Sphere.projected univ (D.indicator V) (p,z)) :=
  projected_regular (fun a _ hn => hV.extended a hn) p

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem respects_projected (hV : Respects V) : Respects (projected univ V) := by
  let E := (A × Space) × Plane
  have hg : Respects (id : E → E) := Respects.ident
  have hn : Respects (fun w : E => w.1.2) := Respects.second (Respects.first hg)
  have hz : Respects (fun w : E => w.2) := Respects.second hg
  have hm : Compatible (admissible A) := globe_compatible.preimage hn
  have hv : Respects (bare V) := respects_velocity hz
    (respects_reflect hn (hV.comp (respects_pair (Respects.first (Respects.first hg)) (respects_paint hn hz))))
  rw [projected_mask]
  intro X p K g h
  exact hv.cut hm K h

variable [FiniteDimensional ℝ A] {L : Set Atom}

theorem projected_definable (hV : DefMap L univ V) : DefMap L univ (projected univ V) := by
  let p := DefMap.var (T := L) (X := (A × Space) × Plane)
  have hn := p.fst.snd
  have hz := p.snd
  have hm : Definable L (admissible A) := hn.test globe_definable
  have hv : DefMap L univ (bare V) := velocity_definable hz
    (reflect_definable hn ((p.fst.fst.pair (paint_definable hn hz)).map hV))
  rw [projected_mask]
  exact indicator_definable (hv.restrict hm (subset_univ _))

end Speissegger.COne.Spherical
