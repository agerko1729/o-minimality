module

public import PeriodHodgeCoordinates.Column
public import PeriodHodgeCoordinates.Division

@[expose] public section

/-!
# Algebraization of a definable holomorphic map to projective space
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalEtale RationalFunctions
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R} {f : Pt R → ℂ}
variable {ι : Type} (p : Pt R → ι → ℂ)

def Regular := ∀ (x : Pt R) (j : ι),p x j ≠ 0 → ∃ a : ι → R,x (a j) ≠ 0 ∧
  ∀ y : Pt R,Collinear (y ∘ a) (p y)

def Defined (E : AffineRings.Affine R) := ∀ i j,RationalSections.Defined E (ratio p i j)

variable {q : Poly n} {j : ι} {a b : ι → R} {e : R}

theorem cancel (h : Holomorphic p t) (hq : q ≠ 0) (hf : Field p t j q a)
    (he : ∀ i,e * a i = read t q * b i) :
    (∀ x : Pt R,Collinear (x ∘ b) (p x)) ∧ ∀ x,p x j ≠ 0 → x (b j) = x e := by
  have hb : ∀ᶠ z in generic n,∀ (x : Pt R),coords t x = z → ∀ i,x (b i) = x e * ratio p i j x := by
    filter_upwards [hf,principal_eval _ _ hq] with z hz hn x hx i
    have hu : x (read t q) ≠ 0 := by rwa [RationalEtale.value,hx]
    apply mul_left_cancel₀ hu
    rw [mul_left_comm,hz x hx i,← map_mul,← map_mul,he]
  constructor
  · apply propagate p h
    filter_upwards [hb] with z hz x hx i k
    simp only [comp_apply,hz _ hx,ratio]
    ring
  intro x hn
  obtain ⟨L⟩ := h x
  have hv := determine (L.u.analytic (b j)).continuousAt (L.u.analytic e).continuousAt hb (by
    filter_upwards [L.u.right,persists p L hn] with z hz hl hh
    simpa [ratio,hl] using hh _ hz j)
  simpa only [L.u.center] using hv

theorem regular [Algebra.Smooth ℂ R] [Fintype ι] {d : Fin n → Derivation ℂ R R}
    (ht : Variation.Coordinates t d) {E : AffineRings.Affine R} (hd : Defined p E)
    (h : Holomorphic p t) : Regular p := by
  intro x j hj
  obtain ⟨q,a,hq,he⟩ := numerators (SpecializationModules.etale ht) (fun i => ratio p i j)
    (fun i => hd i j) (fun i => ratios p h i j)
  obtain ⟨L⟩ := h x
  have hi (i) : ∃ c e : R,x e ≠ 0 ∧ e * a i = read t q * c :=
    division L.u ht ((L.analytic i).div (L.analytic j) (nonzero p L hj)) (comparison p h he L hj i)
  obtain ⟨e,b,hv,hb⟩ := denominators hi
  obtain ⟨hc,hb⟩ := cancel p h hq he hb
  exact ⟨b,by rwa [hb x hj],hc⟩

end SharpPeriods.HodgeCoordinates
