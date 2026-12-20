module

public import PeriodSaitoPolarizations.Travel

@[expose] public section

/-!
# Primitive integral polarizations recover exact parallelism from positive multiples
-/

noncomputable section

namespace SharpPeriods.SaitoPolarizations

open Set Function Filter CategoryTheory AlgebraicGeometry GeometricPeriods
open Schemes (Space Point)
open DeligneStrata (Structure W F)
open DeligneSystems (slot index weights flags depth Span Layers At lo hi Flat Identifies Realized Admissible travel space lattice)
open DeligneDescentFlags (joint)
open DeligneMorphism (Parallel)
open RationalHodge (Agrees)
open DeligneEffective (Effective)
open MixedComparison (V)
open scoped Classical Topology Schemes
set_option autoImplicit false
variable {S : Space} [Smooth S.hom] {P : Pair S} {M : Structure P} {d l : ℕ} {x y : Point S}

open DeligneGradedMap (Grade)
open FiniteHodge (Bil)
variable (v : Ordinary M) {a b : ℤ} {n : ℕ}

abbrev Scaled (B : Forms M a b) (n : ℕ) := ∀x,∃ (C : Grade (M x) a b n) (r : ℝ),0<r ∧ C.H.B=(r:ℂ) • B x

theorem sign {t s : ℝ} (u : 0<t) (w : 0<s) {z : ℂ} (j : (t:ℂ)*z=-((s:ℂ)*z)) :
    (t:ℂ)*z=(s:ℂ)*z := by
  have y : ((t+s:ℝ):ℂ)*z=0 := by rw [Complex.ofReal_add,add_mul,j,neg_add_cancel]
  have d : z=0 := (mul_eq_zero.mp y).resolve_left (Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos u w)))
  rw [d,mul_zero,mul_zero]

theorem normalize (B : Forms M a b) (p : Preserved v B) (w : Scaled B n) :
    ∃ C : Column M a b n,Preserved v (pairing C) ∧ ∀x,DeligneMinimal.Minimal (integers M a b x) (C x).H.B := by
  choose D r h e using w
  choose C t u f m using fun x => DeligneMinimal.normalize (D x)
  let g x := t x*r x
  have b' (x) : 0<g x := mul_pos (u x) (h x)
  have z (x) : (C x).H.B=(g x:ℂ) • B x := by rw [f,e,smul_smul,←Complex.ofReal_mul]
  refine ⟨C,?_,m⟩
  intro x y γ
  let q := act v γ a b
  have s : DeligneMinimal.Proportional ((C x).H.B) ((C y).H.B) q := by
    rw [z,z]
    apply DeligneProportional.change _ _ _ _ (Complex.ofReal_ne_zero.mpr (b' x).ne')
      (Complex.ofReal_ne_zero.mpr (b' y).ne')
    exact ⟨1,one_ne_zero,fun a b => (p _ _ γ a b).trans (one_mul _).symm⟩
  rcases DeligneMinimal.criterion _ _ _ _ q (integral v γ) (C x).full (C y).full
      (C x).integral (C y).integral (m x) (m y) s with m|m
  · exact m
  intro l k
  have h' := m l k
  change (C y).H.B (q l) (q k)=(C x).H.B l k
  rw [z,z] at h' ⊢
  change (g y:ℂ)* B y (q l) (q k)= -((g x:ℂ)* B x l k) at h'
  change (g y:ℂ)* B y (q l) (q k)=(g x:ℂ)* B x l k
  rw [p x y γ] at h' ⊢
  exact sign (b' y) (b' x) h'

theorem scaled (B : Forms M a b) (p : Preserved v B) (w : Scaled B n) : Ready v a b n :=
  let h := normalize v B p w
  ⟨h.choose,h.choose_spec.1⟩


end SharpPeriods.SaitoPolarizations
