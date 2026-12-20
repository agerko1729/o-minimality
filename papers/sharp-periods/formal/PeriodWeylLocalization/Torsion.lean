module

public import PeriodWeylLocalization.Fractions

@[expose] public section

/-!
# The kernel of localization is the f-power torsion
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylLocalization

open SpecializationCenter AlgebraicBundleGrowth AlgebraicBundleShear WeylExtension

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
variable (P : Weyl K n M)

open Finsupp (single)
open Tower (bracket)
open MvPolynomial
variable (f : Poly K n)

def torsion (s : Module.End K M) := ⨆ j : ℕ, (s^j).ker

theorem in_torsion (s : Module.End K M) (v : M) : v ∈ torsion s ↔ ∃ j : ℕ, (s^j) v = 0 := by
  have h : Monotone (fun j : ℕ => (s^j).ker) := monotone_nat_of_le_succ fun j x hx => by
    change (s^(j+1)) x = 0
    rw [pow_succ',Module.End.mul_apply,show (s^j) x = 0 from hx,map_zero]
  exact Submodule.mem_iSup_of_directed _ h.directed_le

theorem shifted (s : Module.End K M) (v : M) : s v ∈ torsion s ↔ v ∈ torsion s := by
  rw [in_torsion,in_torsion]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j+1,by rw [pow_succ,Module.End.mul_apply,hj]⟩
  · rintro ⟨j,hj⟩
    exact ⟨j,by rw [← Module.End.mul_apply,← pow_succ,pow_succ',Module.End.mul_apply,hj,map_zero]⟩

theorem predecessor (s : Module.End K M) :
    ∃ u : Module.End K (M ⧸ torsion s), ∀ v, u ((torsion s).mkQ (s v)) = (torsion s).mkQ v := by
  let T := torsion s
  let b := T.mapQ T s (fun v hv => (shifted s v).mpr hv)
  have he : b.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    obtain ⟨v,rfl⟩ := T.mkQ_surjective x
    change s v ∈ T.mkQ.ker at hx
    change v ∈ T.mkQ.ker
    rw [Submodule.ker_mkQ] at hx ⊢
    exact (shifted s v).mp hx
  obtain ⟨g,hg⟩ := b.exists_leftInverse_of_injective he
  exact ⟨g,fun v => DFunLike.congr_fun hg (T.mkQ v)⟩

theorem kernel_le : (canonical P f).ker ≤ torsion (pos P f) := by
  let s := pos P f
  let T := torsion s
  obtain ⟨u,hu⟩ := predecessor s
  let b := fun j : ℕ => (u^(j+1)).comp T.mkQ
  have he (j v) : b (j+1) (s v) = b j v := by
    change (u^(j+1+1)) (T.mkQ (s v)) = (u^(j+1)) (T.mkQ v)
    rw [pow_succ, Module.End.mul_apply,hu]
  obtain ⟨q,hq,_⟩ := colimit P f b he
  intro v hv
  have ht : q (canonical P f v) = T.mkQ v := by
    change q (stage P f 0 (s v)) = _
    rw [hq]
    simpa only [b,zero_add,pow_one,LinearMap.comp_apply] using hu v
  change v ∈ T
  rw [← T.ker_mkQ]
  change T.mkQ v = 0
  rw [← ht,show canonical P f v = 0 from hv,map_zero]

end SharpPeriods.WeylLocalization
