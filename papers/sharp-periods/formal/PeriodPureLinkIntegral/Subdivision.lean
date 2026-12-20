module

public import PeriodPureLink

@[expose] public section

/-! # Barycentric subdivision preserves integer chains -/

noncomputable section
open Filter Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLinkIntegral
open PureLink
open Cycles.Chains Cycles.Transport PureGerms PureDisk PureCup
open PureHigher (In EqIn)
open RelativeBetti (lattice)
variable {X Y:TopCat.{0}} {n:ℕ} {D:Set X} {x:X} {a b:X→ℂ}

variable {f g:Raw X 1}{u u':Rel D}{v v':Open D}

variable {f' g':Raw X 1} {t t':V X 2}
local notation "B" => PureCup.prod

open RationalHodge (ZC)
variable {T:Type}[TopologicalSpace T]

theorem mesh_integral (n:ℕ)(r:Chain (Delta n) n→ₗ[ℂ]ℂ)(h:∀σ,r (atom σ)∈ZC):r (mesh n)∈ZC:=by
  induction n with
  | zero=>exact h _
  | succ n ih=>
    let p:=r.comp (coning (Cycles.Chains.center (n+1)) n)
    rw [mesh]
    refine ih (p.comp (sides n n)) (fun σ=>?_)
    simp only [LinearMap.comp_apply,sides,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,mapping_atom]
    refine ZC.sum_mem fun j _=>?_
    have l:p (atom ((front j).comp σ))∈ZC:=by unfold p;rw [LinearMap.comp_apply,coning_atom];exact h _
    obtain ⟨m,t⟩:=l
    refine ⟨(-1)^j.val*m,?_⟩
    change (↑((-1)^j.val*m):ℂ)=(-1)^j.val*p (atom _)
    change (m:ℂ)=_ at t
    rw [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,t]

theorem repeated_integral (r:Chain T n→ₗ[ℂ]ℂ)(h:∀σ,r (atom σ)∈ZC)(k:ℕ)(σ:Simp T n):
    r (repeated T n k (atom σ))∈ZC:=by
  induction k generalizing σ with
  | zero=>rw [repeated_zero];exact h _
  | succ k ih=>
    rw [repeated,pow_succ,Module.End.mul_apply,refineChain,action_atom]
    apply mesh_integral n ((r.comp (repeated T n k)).comp (mapping σ n))
    intro τ;rw [LinearMap.comp_apply,mapping_atom]
    exact ih _

theorem evaluate (r:Chain X n→ₗ[ℂ]ℂ)(h:∀σ,r (atom σ)∈ZC)(c:RelativeBetti.IntegralChains.Chain X n):
    r (RelativeBetti.IntegralChains.scalar c)∈ZC:=by
  choose m hm using h
  let a:=Finsupp.linearCombination ℤ m
  have e:(Int.castAddHom ℂ).toIntLinearMap.comp a=(r.restrictScalars ℤ).comp RelativeBetti.IntegralChains.scalar:=by
    apply RelativeBetti.IntegralChains.ext_atoms
    intro i
    change ((a (Finsupp.single i 1)):ℂ)=r (RelativeBetti.IntegralChains.scalar (RelativeBetti.IntegralChains.atom i))
    rw [RelativeBetti.IntegralChains.atom_eq,show a (Finsupp.single i 1)=m i by simp [a]]
    exact hm i
  exact ⟨a c,DFunLike.congr_fun e c⟩

end SharpPeriods.PureLinkIntegral
