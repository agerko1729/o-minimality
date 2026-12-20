module

public import PeriodPrimitiveBetti.Layer

@[expose] public section

/-!
# Rationality of the primitive form up to the specified Weil phase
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


theorem fractions_power (x : V P s) (a : x∈fractions (P.lattice.carrier s)) :
    (N^j) x∈fractions (P.lattice.carrier s) := by
  rw [← AdmissibleBetti.fractions] at a ⊢
  induction j with
  | zero => simpa using a
  | succ m v =>
    obtain ⟨y,t⟩ := v
    rw [pow_succ',Module.End.mul_apply,← t,AdmissibleBetti.compare]
    exact mem_range_self _

variable {γ Z} (p : SaitoNearby.Stalk γ (BoundaryMixed.weights T) (KashiwaraDisc.centers k) Z)
include h p
theorem rational (x y : V P s) (a : x∈B) (b : y∈B)
    (v : x∈fractions (P.lattice.carrier s)) (w : y∈fractions (P.lattice.carrier s)) :
    ∃ r:ℚ,form T i γ j x y=Complex.I^(T.n i+j) * (r:ℂ) := by
  have t := stable_power T D h i j p b
  obtain ⟨r,e⟩ := rational_value T s i x _ a t v (fractions_power γ j y w)
  refine ⟨(-1)^j*r,?_⟩
  rw [form,e,neg_pow,pow_add]
  push_cast
  ring

def linearForm : B →ₗ⋆[ℂ] Module.Dual ℂ B := by
  let f : B →ₗ[ℂ] (flags T).grade s i := ((flags T).low s i).mkQ
  let g : B →ₗ[ℂ] (flags T).grade s i :=
    f.comp ((N^j).restrict (fun _ v => stable_power T D h i j p v))
  exact (-Complex.I)^j • (g.dualMap.comp ((T.graded.H s i).form.comp f))

theorem evaluates (x y : B) :
    linearForm T D h i j p x y=form T i γ j x.val y.val := by
  unfold form value original
  change _=(-Complex.I)^j * (T.graded.H s i).form ((flags T).cls _ _ _) ((flags T).cls _ _ _)
  rw [linear T s i _ x.prop,linear T s i _ (stable_power T D h i j p y.prop)]
  rfl


end SharpPeriods.PrimitiveBetti
