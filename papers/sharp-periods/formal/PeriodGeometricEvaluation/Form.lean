module

public import PeriodGeometricEvaluation.Fiber
public import PeriodBaseChange.Analytic

@[expose] public section

/-!
# Fiber comparison integrates the same differential form as the relative de Rham class
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.GeometricEvaluation

open AlgSphere.Single AlgebraicBundleSheet DeRham Hartshorne
open Cycles Cycles.Chains
open scoped Schemes AffineRings

variable {K R A : Type} [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R]
  [Algebra K R] [IsScalarTower ℂ K R] [CommRing A] [Algebra ℂ A]
  (S : Emb K) (E : Emb R) (F : Emb A) (x : Pt K)
  (g : R →ₐ[ℂ] A) (eq : ∀ b, g (algebraMap K R b) = algebraMap ℂ A (x b))
  {k : ℕ}

open AlgebraicBundleStokes MeasureTheory

variable (ω : Omega K R k) {w : Realization.Representatives (absolute K R).cochains}
  (hw : (absolute K R).cochains.Represents (concrete ω) w)
  (σ : AlgebraicBundleCompare.simplex F univ k)

include hw in
theorem read_form :
    ((realization S E).forms w).ambient.cochain (S.store x) k main
      (atom ((project S E x g eq).comp σ.val)) =
      AlgebraicBundleCompare.read F univ k ((lift x g eq).pull k ω) σ := by
  let L := realization S E
  let p := (project S E x g eq).comp σ.val
  let t := S.store x
  let f := (layout S E).coords.place t main
  let u := ((realization S E).forms w).ambient.field t k main
  change Chains.extend (fun ρ : Simp (node S E x) k => Cycles.Chains.integrate (f.comp ρ) u) (atom p) = _
  rw [extend_atom]
  obtain ⟨_,hs⟩ := project_tame S E F x g eq σ
  obtain ⟨_,ht⟩ := σ.prop.2
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Cycles.analytic_ae hs),ae_restrict_of_ae (Cycles.analytic_ae ht),
    ae_restrict_mem (Cycles.compact_simplex k).isClosed.measurableSet] with z hz hy he
  let a := Diagram.Charted.test (layout S E).coords t (sample p) z (hz he)
  let b : Intrinsic.Test ((AlgebraicBundleSheet.frame F).map '' univ) k :=
    ⟨sample ((AlgebraicBundleSheet.frame F).map.comp σ.val),z,hy he,Eventually.of_forall fun _ => ⟨_,mem_univ _,rfl⟩⟩
  have e : L.sample (mem_univ t) a (Cycles.frame k) =
      (lift x g eq).sample ((readAlg F univ).sample b (Cycles.frame k)) := by
    apply RelativeBase.read_sample (readAlg F univ) b _ (L.reads t (mem_univ _) main) a _ rfl
    intro c
    apply Eventually.of_forall
    intro y
    let h := σ.val (asDelta y)
    refine ((layout S E).value_at main c t _).trans ?_
    exact (E.value_store c (h.comp g)).trans (F.value_store (g c) h).symm
  refine (L.read_density (mem_univ t) hw (sample p) z (hz he)).trans ?_
  let v : Completed K (ideal (⊤ : Ideal R) main) k := concrete ω k main
  have hv : Adic.Lifts (ideal (⊤ : Ideal R) main) 1 v ω := by
    rw [show v = AdicCompletion.of (ideal (⊤ : Ideal R) main) _ ω from concrete_eq _ main]
    exact Adic.of _ _ _
  refine ((L.sample (mem_univ t) a (Cycles.frame k)).compute _ le_rfl hv).trans ?_
  rw [e]
  exact ((lift x g eq).read_pull _ ω).symm.trans ((Integral.good _ _).value b).symm

end SharpPeriods.GeometricEvaluation
