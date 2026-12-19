module

public import PeriodBundle.Cover
public import PeriodBundle.Gauge
public import PeriodBundle.Pullback

@[expose] public section

/-!
# Algebraic input for one embedded flat system
-/

namespace SharpPeriods.Bundle

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Pullbacks of regular rational functions
-/

section Sub

open Matrix Exponential SharpLN.LN Boxes AlgebraicChart Horizontal MvPolynomial

namespace Rational

variable {m j v r : ℕ} {W : Set (Space m)} {U : Set (Space j)}
  {φ : Space m → Space j} {f : Space j → ℂ} (hφ : ∀ i, Rational W (fun x => φ x i))

include hφ in
theorem substitution (p : CPoly j) : Rational W (fun x => eval (φ x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using const (U := W) a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,eval_X] using hp.mul (hφ i)

theorem comp (hf : Rational U f) (hφ : ∀ i, Rational W (fun x => φ x i)) (hi : MapsTo φ W U) :
    Rational W (f ∘ φ) := by
  obtain ⟨p,hp⟩ := hf
  have hn := substitution hφ p.num
  have hd := (substitution hφ p.den).inv (fun _ hx => (hp _ (hi hx)).1)
  obtain ⟨q,hq⟩ := hn.mul hd
  refine ⟨q,fun x hx => ⟨(hq x hx).1,?_⟩⟩
  exact (hq x hx).2.trans ((div_eq_mul_inv ..).symm.trans (hp _ (hi hx)).2)

end Rational

variable {m v r : ℕ} (U : Set (Space m)) (Q : Space m → Rect v r)

def RegularMatrix := ∀ i k, Rational U (fun x => Q x i k)

namespace RegularMatrix

variable {U Q} (h : RegularMatrix U Q)

def fractions := fun i k => (h i k).choose

theorem regular (x : Space m) (hx : x ∈ U) (i k) : (h.fractions i k).regular x :=
  ((h i k).choose_spec _ hx).1

theorem values_eq (x : Space m) (hx : x ∈ U) : values h.fractions x = Q x :=
  Matrix.ext fun i k => ((h i k).choose_spec _ hx).2

include h in
theorem comp {n : ℕ} {V : Set (Space n)} {φ : Space n → Space m}
    (hφ : ∀ i, Rational V (fun x => φ x i)) (hi : MapsTo φ V U) : RegularMatrix V (Q ∘ φ) :=
  fun i k => (h i k).comp hφ hi

end RegularMatrix

end Sub

/-!
## Algebraic input for one embedded flat system
-/

section Model

open Matrix Exponential SharpLN.LN Boxes AlgebraicChart Horizontal

variable {j r v : ℕ} (B : Flat j r)

structure Projection where
  n : ℕ
  a : ℕ
  chart : Affine n a
  map : Fin j → Fraction (n+a)
  regular : ∀ x ∈ chart.good, ∀ i, (map i).regular x
  into : MapsTo (point map) chart.good B.base

namespace Projection

variable {B} (P : Projection B)

abbrev base := point P.map

theorem rational (i : Fin j) : Rational P.chart.good (fun x => P.base x i) :=
  ⟨P.map i,fun _ hx => ⟨P.regular _ hx i,rfl⟩⟩

theorem analytic : AnalyticOnNhd ℂ P.base P.chart.good :=
  fun x hx => AnalyticAt.pi fun i => (P.map i).analytic (P.regular x hx i)

def pull := B.pull P.analytic P.into

end Projection

/-- A meromorphic gauge of the pulled-back algebraic connection.
It suffices that the residues of its logarithmic extension have
real spectrum, or that the original system passes the transverse
monodromy test. -/
structure Logarithmic where
  proj : Projection B
  gauge : Frame proj.pull
  circles : proj.pull.Circles

namespace Logarithmic

variable {B} {P : Projection B} (F : Frame P.pull)

def ofReal (h : F.extension.RealResidues) : Logarithmic B :=
  ⟨P,F,F.extension.circles_of_real h⟩

def ofRational (h : F.extension.RationalResidues) : Logarithmic B :=
  ⟨P,F,(F.quasi h).circles⟩

def ofTransverse (h : P.pull.Transverse) : Logarithmic B := ⟨P,F,h.quasi.circles⟩

variable (L : Logarithmic B) {Q : Space j → Rect v r} (hQ : RegularMatrix B.base Q)

include hQ in
theorem output : RegularMatrix L.proj.chart.good (Q ∘ L.proj.base) := hQ.comp L.proj.rational L.proj.into

def sheet : Sheet j v where
  n := L.proj.n
  a := L.proj.a
  r := r
  l := r
  chart := L.proj.chart
  map := L.proj.map
  output := (L.output hQ).fractions
  map_regular := L.proj.regular
  output_regular := (L.output hQ).regular
  connection := L.proj.pull
  frame := L.gauge.extension
  circles := L.circles

theorem computes {x : Space (L.proj.n+L.proj.a)} (hx : x ∈ L.proj.chart.good) (u : Horizontal.Vector r) :
    (L.sheet hQ).result x u = Q (L.proj.base x) *ᵥ u := by
  change values (L.output hQ).fractions x *ᵥ u = _
  rw [(L.output hQ).values_eq _ hx]
  rfl

end Logarithmic

end Model

end
end SharpPeriods.Bundle
