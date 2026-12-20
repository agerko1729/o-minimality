module

public import PeriodRationalHodge.Form
public import PeriodRationalHodge.Denominator
public import PeriodRelativeBettiDegrees.Components

@[expose] public section

/-!
# One positive denominator for every weight and every fiber on a finite-type stratum
-/

noncomputable section

open Set Filter Function Module
open scoped Classical Topology

namespace SharpPeriods.RationalHodge

open CategoryTheory AlgebraicGeometry GeometricPeriods GeometricComparison HodgeBundles
open Hodge.Decomposition MixedComparison
open scoped Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {depth : Fin l → ℕ}
  {D : Image P} {B : Bifiltered D.F depth} (z : Data P depth)

open RelativeBetti unitInterval
variable {s t : Schemes.Point S} (γ : Path s t) (u : I) {x : Schemes.Point S} (hx : γ u = x)

def Scaled (x : Schemes.Point S) (a : ℕ) := ∀ i, IntegralForm (Z z x i) (z.2.H x i).B a

variable {z} (w : Weights z) (r : RationalData z)
include w r

theorem pointwise (x : Schemes.Point S) : ∃ n : ℕ, ∀ k ≥ n, Scaled z x (Nat.factorial k) := by
  obtain ⟨n,hn⟩ := Degrees.finite_bound
    (fun (i : Fin l) (k : ℕ) => IntegralForm (Z z x i) (z.2.H x i).B k.factorial) (by
      intro i
      have hz : Z z x i ⊆ Q z x i := (fraction_eq z x i) ▸ integral _
      obtain ⟨m,hm,hp⟩ := denominator (full w r x i) (z.2.H x i).B
        (fun v hv c hc => r.values x i v (hz hv) c (hz hc))
      refine ⟨m,fun k hk v hv c hc => ?_⟩
      obtain ⟨b,hb⟩ := Nat.dvd_factorial hm hk
      rw [hb,mul_comm,mul_smul]
      exact ZC.toAddSubgroup.nsmul_mem (hp v hv c hc) b)
  exact ⟨n,fun k hk i => hn i k hk⟩

theorem pathwise (γ : Path s t) (a : ℕ) (h : Scaled z s a) : Scaled z t a := by
  intro i v hv b hb
  obtain ⟨v,rfl⟩ := (act γ 1 γ.target w i).surjective v
  obtain ⟨b,rfl⟩ := (act γ 1 γ.target w i).surjective b
  rw [pairing γ 1 γ.target w i r]
  exact h i v ((preserves_integral γ 1 γ.target w i v).mp hv)
    b ((preserves_integral γ 1 γ.target w i b).mp hb)

theorem uniform [CompactSpace S.left] : ∃ a : ℕ, 0 < a ∧ ∀ x, Scaled z x a := by
  let _ := Degrees.components _ (IntegralChains.finite_scheme S 0)
  obtain ⟨n,hn⟩ := Degrees.uniform (Schemes.Point S) (fun x k => Scaled z x k.factorial)
    (pointwise w r) (fun γ k => pathwise w r γ k.factorial)
  exact ⟨n.factorial,Nat.factorial_pos n,fun x => hn x n le_rfl⟩

end SharpPeriods.RationalHodge
