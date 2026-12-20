module

public import PeriodApparentMeromorphic.Theorem

@[expose] public section

/-!
# Straight lines in a local analytic inverse
-/

namespace SharpPeriods.ApparentArcs

open Set Function Filter ApparentDivisor ApparentMeromorphic RationalEtale

set_option autoImplicit false

noncomputable section

/-!
## Coordinate velocities along complex analytic curves
-/

section xDerive

open scoped Classical Topology AffineRings
variable {A : Type} [CommRing A] [Algebra ℂ A]
  {n : ℕ} {t : Fin n → A} {d : Fin n → Derivation ℂ A A} (h : Variation.Coordinates t d)

variable (w : ℂ → Pt A) (z : ℂ) (D : Derivation ℂ A A)

def Analytic (w : ℂ → Pt A) (z : ℂ) := ∀ a, AnalyticAt ℂ (fun b => w b a) z

def Moves (w : ℂ → Pt A) (z : ℂ) (D : Derivation ℂ A A) :=
  ∀ a, HasDerivAt (fun b => w b a) (w z (D a)) z

include h in
theorem moves (ha : Analytic w z) (he : ∀ i, HasDerivAt (fun b => w b (t i)) (w z (D (t i))) z) :
    Moves w z D := by
  let g := fun a => deriv (fun b => w b a) z
  have hb (c : ℂ) : g (algebraMap ℂ A c) = 0 := by simp [g]
  have hs (a b : A) : g (a + b) = g a + g b := by
    simp only [g,map_add,deriv_fun_add (ha a).differentiableAt (ha b).differentiableAt]
  have hm (a b : A) : g (a * b) = w z a * g b + w z b * g a := by
    simp only [g,map_mul,deriv_fun_mul (ha a).differentiableAt (ha b).differentiableAt]
    ring
  let _ := (w z).toRingHom.toAlgebra
  let _ : IsScalarTower ℂ A ℂ := IsScalarTower.of_algebraMap_eq fun c => ((w z).commutes c).symm
  let D' := Variation.Coordinates.slope (w z) g hb hs hm
  let D'' := Variation.Coordinates.slope (w z) (fun b => w z (D b)) (by simp)
    (fun _ _ => by rw [map_add,map_add]) (fun _ _ => by simp [D.leibniz])
  have eqn : D' = D'' := h.separates fun i => (he i).deriv
  intro a
  have ha' : g a = w z (D a) := congrArg (fun D : Derivation ℂ A ℂ => D a) eqn
  rw [← ha']
  exact (ha a).differentiableAt.hasDerivAt

theorem analytic_nhds [Algebra.FiniteType ℂ A] (ha : Analytic w z) : ∀ᶠ y in 𝓝 z, Analytic w y := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  filter_upwards [eventually_all.mpr (fun a : s => (ha a).eventually_analyticAt)] with y hy a
  have he : a ∈ Algebra.adjoin ℂ (s : Set A) := by rw [hs]; trivial
  induction he using Algebra.adjoin_induction with
  | mem a ha => exact hy ⟨a,ha⟩
  | algebraMap r => simp only [AlgHom.commutes]; exact analyticAt_const
  | add a b _ _ ia ib => simp only [map_add]; exact ia.fun_add ib
  | mul a b _ _ ia ib => simp only [map_mul]; exact ia.fun_mul ib

end xDerive

/-!
## Straight lines in a local analytic inverse
-/

section xLine

open scoped Classical Topology AffineRings
variable {A : Type} [CommRing A] [Algebra ℂ A]
  {n : ℕ} {t : Fin n → A} {d : Fin n → Derivation ℂ A A} (h : Variation.Coordinates t d)

variable {x : Pt A} (u : RationalSections.Local t x) (v : Fin n → ℂ)

def line (z : ℂ) := u.g (coords t x + z • v)

theorem center : line u v 0 = x := by rw [line,zero_smul,add_zero,u.center]

theorem coord_limit : Tendsto (fun z : ℂ => coords t x + z • v) (𝓝 0) (𝓝 (coords t x)) := by
  have hc : ContinuousAt (fun z : ℂ => coords t x + z • v) 0 := by fun_prop
  simpa only [ContinuousAt,zero_smul,add_zero] using hc

theorem limit : Tendsto (line u v) (𝓝 0) (𝓝 x) := u.tendsto.comp (coord_limit v)

theorem projects : ∀ᶠ z in 𝓝 (0 : ℂ), coords t (line u v z) = coords t x + z • v :=
  (coord_limit v).eventually u.right

theorem analytic : Analytic (line u v) 0 := by
  intro a
  have ha : AnalyticAt ℂ (fun z : ℂ => coords t x + z • v) 0 := by fun_prop
  have he := u.analytic a
  rw [show coords t x = coords t x + (0:ℂ) • v by simp] at he
  exact he.comp (f := fun z : ℂ => coords t x + z • v) ha

include h in
theorem moving [Algebra.FiniteType ℂ A] : ∀ᶠ z in 𝓝 (0:ℂ), Moves (line u v) z (direction d v) := by
  filter_upwards [analytic_nhds _ _ (analytic u v),(projects u v).eventually_nhds] with z hz he
  apply moves h _ _ _ hz
  intro i
  rw [ApparentLattice.constant_dir h,AlgHom.commutes]
  have hi : (fun b => line u v b (t i)) =ᶠ[𝓝 z] fun b => x (t i) + b * v i :=
    he.mono (fun _ hb => congrFun hb i)
  simpa using (((hasDerivAt_id z).mul_const (v i)).const_add (x (t i))).congr_of_eventuallyEq hi

def arc [Algebra.FiniteType ℂ A] : Arc x (direction d v) where
  point := line u v
  center := center u v
  analytic := analytic u v
  velocity a := ((moving h u v).filter_mono nhdsWithin_le_nhds).mono fun _ hz => hz a

include h in
theorem avoids [Algebra.FiniteType ℂ A] {q p : A} {l : ℕ} (hq : q ∣ p^l) (hd : x (direction d v p) ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), line u v z q ≠ 0 := by
  rcases (analytic u v p).eventually_eq_or_eventually_ne (analyticAt_const (v := 0)) with he | he
  · apply False.elim
    apply hd
    have hh := (moving h u v).self_of_nhds p
    rw [center] at hh
    exact hh.unique ((hasDerivAt_const (0:ℂ) 0).congr_of_eventuallyEq he)
  filter_upwards [he] with z hz hc
  obtain ⟨b,hb⟩ := hq
  apply pow_ne_zero l hz
  rw [← map_pow,hb,map_mul,hc,zero_mul]

end xLine

end
end SharpPeriods.ApparentArcs
