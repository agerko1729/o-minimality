module

public import PeriodAlgebraicBundleFree.Stalks

@[expose] public section

/-!
# The polynomial leading term along every complex line in a chart
-/

noncomputable section

open Set Filter Function MvPolynomial
open scoped Classical Topology SharpPeriods.AffineRings

namespace SharpPeriods.SmoothCover

abbrev Point (A : Type) [CommRing A] [Algebra ℂ A] := A →ₐ[ℂ] ℂ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev Vec (n : ℕ) := Fin n → ℂ

/-- Complex points parametrized near the origin, with centered
algebraic coordinates. Only continuity is used in the jet argument. -/
structure Germ (A : Type) [CommRing A] [Algebra ℂ A] (n : ℕ) where
  point : Vec n → Point A
  t : Fin n → A
  continuous : ∀ b, ContinuousAt (fun x => point x b) 0
  coord : ∀ᶠ x in 𝓝 0, ∀ i, point x (t i) = x i

variable {A : Type} [CommRing A] [Algebra ℂ A] {n : ℕ}
namespace Germ
variable (G : Germ A n)

abbrev ideal := RingHom.ker (G.point 0)
abbrev axes := Ideal.span (range G.t)
abbrev read : Poly n →ₐ[ℂ] A := aeval G.t

theorem at_zero (i : Fin n) : G.point 0 (G.t i) = 0 := G.coord.self_of_nhds i

theorem line (v : Vec n) : Tendsto (fun z : ℂ => z • v) (𝓝[≠] 0) (𝓝 0) := by
  have h : Continuous (fun z : ℂ => z • v) := by fun_prop
  simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))

def Jet (k : ℕ) (a : A) := ∃ p : Poly n, a - G.read p ∈ G.ideal^(k+1) ∧
  ∀ v : Vec n, Tendsto (fun z : ℂ => G.point (z • v) a / z^k) (𝓝[≠] 0) (𝓝 (eval v p))

theorem first (a : A) : G.Jet 0 a := by
  refine ⟨C (G.point 0 a),?_,fun v => ?_⟩
  · rw [zero_add,pow_one]
    change G.point 0 (a - G.read _) = 0
    simp [read]
  · simpa [comp_def] using (G.continuous a).tendsto.comp (line v)

theorem zero (k : ℕ) : G.Jet k 0 := ⟨0,by simp,fun _ => by simp⟩

variable {G} {a b : A} {k : ℕ}

theorem Jet.add (h : G.Jet k a) (g : G.Jet k b) : G.Jet k (a+b) := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := g
  refine ⟨p+q,?_,fun v => ?_⟩
  · rw [map_add,add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  · simpa only [map_add,add_div] using (ep v).add (eq v)

theorem Jet.axis (h : G.Jet k b) (i : Fin n) : G.Jet (k+1) (G.t i * b) := by
  obtain ⟨p,hp,ep⟩ := h
  refine ⟨X i*p,?_,fun v => ?_⟩
  · rw [map_mul,show G.read (X i) = G.t i from aeval_X _ _,← mul_sub,pow_succ']
    exact Ideal.mul_mem_mul (G.at_zero i) hp
  · rw [map_mul,eval_X]
    apply ((ep v).const_mul (v i)).congr'
    filter_upwards [(line v).eventually G.coord,self_mem_nhdsWithin] with z hz he
    rw [map_mul,hz i,Pi.smul_apply,smul_eq_mul,pow_succ']
    field_simp [show z ≠ 0 from he]

end Germ

end SharpPeriods.SmoothCover
