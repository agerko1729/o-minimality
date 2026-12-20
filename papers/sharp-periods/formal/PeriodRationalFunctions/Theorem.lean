module

public import PeriodRationalFunctions.Separate
public import PeriodAffineRings.AffineMaps
public import PeriodSphere.Slice

@[expose] public section

/-!
# Holomorphic functions with definable graphs
-/

namespace SharpPeriods.RationalFunctions

open Set Function Filter

set_option autoImplicit false

noncomputable section

open scoped Classical
open SharpLN.LN Boxes AffineRings
open Stokes.Description (Tuple)
open Converse (Def)
open CurveComparison (number plane)
variable {n k : ℕ} {H : Poly n} {f : V n → ℂ}

def slice (H : Poly n) (a b : V n) : Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) H

theorem slice_eval (H : Poly n) (a b : V n) (t : ℂ) :
    (slice H a b).eval t = MvPolynomial.eval (line a b t) H := by
  unfold slice
  induction H using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add,Polynomial.eval_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.eval_mul,hp,map_mul,MvPolynomial.eval_X,MvPolynomial.aeval_X]
    simp [line]; exact .inl (mul_comm _ _)

theorem line_analytic (a b : V n) (t : ℂ) : AnalyticAt ℂ (line a b) t :=
  analyticAt_const.add (analyticAt_id.smul analyticAt_const)

theorem lines (h : ∀ a b (s : Finset ℂ), (∀ t, t ∉ s ↔ line a b t ∈ principal H) →
    CurveComparison.Regular s (f ∘ line a b)) : OnLines (principal H) f := by
  intro a b
  by_cases he : slice H a b = 0
  · refine ⟨0,1,one_ne_zero,fun t ht => (ht ?_).elim⟩
    rw [← slice_eval,he,Polynomial.eval_zero]
  let s := (slice H a b).roots.toFinset
  have hs t : t ∉ s ↔ line a b t ∈ principal H := by
    rw [show t ∉ s ↔ ¬ (slice H a b).IsRoot t by simp [s,Polynomial.mem_roots he]]
    exact not_congr (by rw [Polynomial.IsRoot,slice_eval])
  obtain ⟨p,q,he⟩ := h a b s hs
  obtain ⟨t,ht⟩ := s.exists_notMem
  refine ⟨p,q,fun hq => (he t ht).1 (by rw [hq,Polynomial.eval_zero]),fun z hz => ?_⟩
  obtain ⟨hn,hu⟩ := he z ((hs z).mpr hz)
  exact (mul_comm _ _).trans ((eq_div_iff hn).mp hu)

def Graph (U : Set (V n)) (f : V n → ℂ) := valueGraph (decode ⁻¹' U) (fun x => plane (f (decode x)))

theorem tuple {g : RealSpace k → V n} (h : ∀ i, AffineRings.CPoly (fun x => g x i)) :
    Tuple (fun x => encode (g x)) := Tuple.append (fun i => (h i).real) (fun i => (h i).imag)

theorem graph_line (h : Def Leaves (Graph (principal H) f)) (a b : V n) (s : Finset ℂ)
    (hs : ∀ t, t ∉ s ↔ line a b t ∈ principal H) : Def Leaves (CurveComparison.Graph s (f ∘ line a b)) := by
  let g (w : RealSpace (2+2)) := Fin.append (initial w) (encode (line a b (number (suffix w))))
  have h1 : AffineRings.CPoly (fun w : RealSpace (2+2) => number (suffix w)) :=
    (AffineRings.CPoly.coord (0 : Fin 1)).copy (Volumes.Copy.right 2 2)
  have hg : Tuple g := (Tuple.copy (Volumes.Copy.left 2 2)).append
    (tuple fun i => (AffineRings.CPoly.const (a i)).add (h1.mul (AffineRings.CPoly.const (b i))))
  have he : CurveComparison.Graph s (f ∘ line a b) = g ⁻¹' Graph (principal H) f := by
    ext (x : RealSpace (2+2))
    change (number (suffix x) ∉ s ∧ initial x = plane (f (line a b (number (suffix x))))) ↔
      decode (suffix (g x)) ∈ principal H ∧ initial (g x) = plane (f (decode (suffix (g x))))
    simp only [g,suffix_append,initial_append,decode_encode,hs]
  rw [he]
  exact Sphere.preimage h hg

theorem rational (h : Def Leaves (Graph (principal H) f)) (ha : AnalyticOnNhd ℂ f (principal H)) :
    Rational (principal H) f :=
  separate _ _ _ ha.continuousOn (lines fun a b s hs =>
    CurveComparison.regular_of_definable (graph_line h a b s hs)
      (fun t ht => (ha _ ((hs t).mp ht)).comp (line_analytic a b t)))

def Claims : Prop :=
  (∀ (m : ℕ) (g : Poly m) (u : V m → ℂ), ContinuousOn u (principal g) → OnLines (principal g) u →
    Rational (principal g) u) ∧
  (∀ (m : ℕ) (g : Poly m) (u : V m → ℂ), Def Leaves (Graph (principal g) u) →
    AnalyticOnNhd ℂ u (principal g) → Rational (principal g) u)

theorem verified : Claims := ⟨separate,@rational⟩

end
end SharpPeriods.RationalFunctions
