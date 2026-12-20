module

public import PeriodPrimitiveBetti.Sesquilinear

@[expose] public section

/-!
# Polarization and the radical of the primitive pairing on the rational cohomology stalk
-/

noncomputable section

namespace SharpPeriods.PrimitiveBetti

open Set Function AlgebraicGeometry GeometricPeriods DeligneGeometry
open MixedComparison (V)
open MixedFlags (betti)
open MixedSubobjects (ofMixed)
open RationalHodge (fractions)
open AdmissibleBetti (NC)
open scoped Schemes Classical ComplexOrder
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (s : Schemes.Point S) (i : Fin l)
variable {s} (γ : Path s s) (Z : Mixed (P.lattice.carrier s)) (j : ℕ)
local notation "A" => MixedFlags.System.W T (Fin.castSucc i) s
local notation "B" => upper T s i
local notation "L" => ofMixed Z
local notation "N" => NC P γ
local notation "u" => k (Fin.val i)


local notation "R₀" => form T i γ j
local notation "S₀" => types T i γ Z j
local notation "K₀" => primitive T i γ Z j
local notation "D₀" => base T i Z j
local notation "L₀" => layer T i Z j

structure Relations : Prop where
  lower : ∀ x∈L₀,∀ y∈L₀,x∈D₀ ∨ y∈D₀ → R₀ x y=0
  orthogonal : ∀ p q,p≠q → ∀ x∈S₀ p,∀ y∈S₀ q,R₀ x y=0
  positive : ∀ p,∀ x∈S₀ p,x∉D₀ → 0<(-1:ℝ)^(p-T.a i) • R₀ x x

structure Polarized : Prop where
  decomposition : Decomposition T i γ Z j
  sesqui : ∃ f : B →ₗ⋆[ℂ] Module.Dual ℂ B,∀ x y,f x y=R₀ x.val y.val
  phase : ∀ x y,x∈B → y∈B → x∈fractions (P.lattice.carrier s) → y∈fractions (P.lattice.carrier s) →
    ∃ r:ℚ,R₀ x y=Complex.I^(T.n i+j) * (r:ℂ)
  relations : Relations T i γ Z j
  left : ∀ x∈K₀,(∀ y∈K₀,R₀ x y=0) ↔ x∈D₀
  right : ∀ y∈K₀,(∀ x∈K₀,R₀ x y=0) ↔ y∈D₀

variable (p : SaitoNearby.Stalk γ (BoundaryMixed.weights T) (KashiwaraDisc.centers k) Z)
include h p
theorem polarized (w : Relations T i γ Z j) : Polarized T i γ Z j := by
  have d' := decomposition T D h i j p
  let f := linearForm T D h i j p
  have l (x y : B) : f x y=R₀ x.val y.val := evaluates T D h i j p x y
  have b : K₀≤B := inf_le_left.trans inf_le_left
  have m (x y z : V P s) (a : x∈K₀) (a' : y∈K₀) (a'' : z∈K₀) :
      R₀ (x+y) z=R₀ x z+R₀ y z ∧ R₀ z (x+y)=R₀ z x+R₀ z y := by
    let t : B := ⟨x,b a⟩
    let v : B := ⟨y,b a'⟩
    let r : B := ⟨z,b a''⟩
    have e : f (t+v) r=f t r+f v r ∧ f r (t+v)=f r t+f r v := by simp
    simp only [l] at e
    exact e
  have u' (s' : ℤ) (x : V P s) (hx : x∈S₀ s') (y : R₀ x x=0) : x∈D₀ := by
    by_contra v
    have t := w.positive _ _ hx v
    rw [y,smul_zero] at t
    exact lt_irrefl _ t
  refine ⟨d',⟨f,l⟩,rational T D h i j p,w,fun x hx => ⟨?_,?_⟩,fun x hx => ⟨?_,?_⟩⟩
  · exact KashiwaraPrimitive.detects d'.types (fun _ a _ a' _ a'' => (m _ _ _ a a' a'').1) w.orthogonal u' hx
  · exact fun t _ hy => w.lower _ hx.1 _ hy.1 (.inl t)
  · exact KashiwaraPrimitive.detects (q:=fun v z => R₀ z v) d'.types
      (fun _ a _ a' _ a'' => (m _ _ _ a a' a'').2)
      (fun _ _ y _ a _ a' => w.orthogonal _ _ y.symm _ a' _ a) u' hx
  exact fun t _ hy => w.lower _ hy.1 _ hx.1 (.inr t)


end SharpPeriods.PrimitiveBetti
