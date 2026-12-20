module

public import PeriodSmoothCover.Inverse
public import PeriodAlteration.Point

@[expose] public section

/-!
# Each equation of the closed set vanishes on an entire coordinate face
-/

noncomputable section

open Set Filter Function MvPolynomial
open scoped Classical Topology SharpPeriods.AffineRings

namespace SharpPeriods.SmoothCover

open Alteration Alteration.Circuit AlgebraicChart
variable {n : ℕ} {P : SmoothCover.Poly n} (C : Alteration.Chart (pol P))
  {p : Vec (n+C.a)} (hp : p ∈ C.V.part)

include hp in
theorem factor {v : Vec n → Vec (n+C.a)} (hv : Regular v 0) (he : v 0 = p)
    (hu : ∀ᶠ t in 𝓝 0, v t ∈ C.V.part ∧ C.V.u (v t) = C.V.u p + t)
    {q : Poly n} (hq : q ∣ P) :
    ∃ (a : Exp n) (u : Vec n → ℂ), Fits (C.V.u p) a ∧ ∀ᶠ t in 𝓝 0, u t ≠ 0 ∧ eval (evaluate C.π (v t)) q = mon a t * u t := by
  let f := fun r t => MvPolynomial.eval (evaluate C.π (v t)) r
  have reg (r) : Regular (f r) 0 := (hv.post (.evaluate C.π)).post (.mv r)
  obtain ⟨r,hr⟩ := hq
  obtain ⟨u,hu',h₀,eq⟩ := C.normal_at hp hv he hu
  let a := active C.e (C.V.u p)
  have hm : (fun t => f q t * f r t) =ᶠ[𝓝 0] fun t => mon a t * u t := by
    filter_upwards [eq] with t ht
    change eval _ q * eval _ r = _
    rw [← map_mul,← hr]
    exact ht
  have ha : Fits (C.V.u p) a := fun i hi => by simp [a,active,hi]
  have keep := (((Keeps.mon ha).mul (Keeps.unit h₀) (mon_regular a _) hu').congr hm.symm).factor
  have h : Normal (fun t => f q t * f r t) := ⟨a,u,hu',h₀,hm⟩
  obtain ⟨b,w,hw,hn,ew⟩ := (h.factors (reg q) (reg r)).1
  exact ⟨b,w,keep.fits ew,(hw.analytic.continuousAt.eventually_ne hn).and ew⟩

def support (b : Vec n) := Finset.univ.filter fun i => b i = 0

include hp in
theorem face_vanish {v : Vec n → Vec (n+C.a)} (hv : Regular v 0) (he : v 0 = p)
    (hu : ∀ᶠ t in 𝓝 0, v t ∈ C.V.part ∧ C.V.u (v t) = C.V.u p + t)
    {q : Poly n} (hq : q ∣ P) {J : Finset (Fin n)}
    (hh : ∃ᶠ y in 𝓝 p, y ∈ C.V.part ∧ support (C.V.u y) = J ∧ eval (evaluate C.π y) q = 0) :
    ∀ᶠ t in 𝓝 0, eval (evaluate C.π (v (Face.mask J t))) q = 0 := by
  obtain ⟨a,u,ha,eq⟩ := factor C hp hv he hu hq
  have ht : Tendsto (fun y => C.V.u y - C.V.u p) (𝓝 p) (𝓝 0) := by
    simpa using ((continuous_pi C.V.u_continuous).tendsto p).sub_const (C.V.u p)
  have hin := Face.undo C.V hp hv.analytic.continuousAt he hu
  obtain ⟨y,⟨hy,e,hz⟩,⟨hn,h⟩,hu⟩ := (hh.and_eventually ((ht.eventually eq).and hin)).exists
  rw [hu hy,hz] at h
  have hm : mon a (C.V.u y - C.V.u p) = 0 := (mul_eq_zero.mp h.symm).resolve_right hn
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hm
  have hn : a i ≠ 0 := fun h => by simp [h] at hi
  have hy : C.V.u y i = 0 := by
    by_contra h
    exact pow_ne_zero _ (by simpa [ha.mark hn] using h) hi
  have hj : i ∈ J := e ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩
  filter_upwards [(Face.mask_lim J).eventually eq] with t h
  rw [h.2,mon_vanish hn (show Face.mask J t i = 0 by simp [Face.mask,hj]),zero_mul]

end SharpPeriods.SmoothCover
