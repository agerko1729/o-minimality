module

public import PeriodRationalSections.Definable

@[expose] public section

/-!
# Definable tests for continuity of complex scalar graphs
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalSections (D cnumber cplane)
open AffineRings (CPoly)
open CurveComparison SharpLN.LN Boxes Volumes
variable {n : ℕ} {s : Finset ℂ} {f : ℂ → ℂ}

def value (s : Finset ℂ) (f : ℂ → ℂ) (z w : ℂ) := z ∉ s ∧ w = f z

theorem values (h : Converse.Def Leaves (Graph s f)) {z w : RealSpace n → ℂ}
    (hz : CPoly z) (hw : CPoly w) : D (fun x => value s f (z x) (w x)) := by
  have he := Sphere.preimage h ((cplane hw).append (cplane hz))
  refine D.iff' he fun x => ?_
  let u := Fin.append (plane (w x)) (plane (z x))
  change (number (suffix u) ∉ s ∧ initial u = plane (f (number (suffix u)))) ↔ _
  simp only [u,initial_append,suffix_append,number_plane,plane_inj.eq_iff,value]

theorem ex {P : RealSpace n → ℂ → Prop}
    (h : D (fun z : RealSpace (n+2) => P (initial z) (number (suffix z)))) :
    D (fun x => ∃ y,P x y) :=
  (D.ex (p := fun x y => P x (number y)) h).iff' fun _ =>
    ⟨fun ⟨y,h⟩ => ⟨_,h⟩,fun ⟨z,h⟩ => ⟨plane z,by rwa [number_plane]⟩⟩

theorem all {P : RealSpace n → ℂ → Prop}
    (h : D (fun z : RealSpace (n+2) => P (initial z) (number (suffix z)))) :
    D (fun x => ∀ y,P x y) := by
  simpa only [not_exists,not_not] using (ex (P := fun x y => ¬P x y) h.neg).neg

def close (a b d : ℂ) := dist a b < ‖d‖

theorem square {u : RealSpace n → ℂ} (h : CPoly u) :
    Stokes.Description.Poly (fun x => ‖u x‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply]
  exact (h.real.mul h.real).add (h.imag.mul h.imag)

theorem test {a b d : RealSpace n → ℂ} (ha : CPoly a) (hb : CPoly b) (hd : CPoly d) :
    D (fun x => close (a x) (b x) (d x)) := by
  have he : CPoly (fun x => a x - b x) := ⟨ha.real.sub hb.real,ha.imag.sub hb.imag,ha.smooth.sub hb.smooth⟩
  refine (D.signs ((square hd).le (square he))).neg.iff' fun x => ?_
  rw [close,dist_eq_norm,not_le,sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

end SharpPeriods.HodgeCoordinates
