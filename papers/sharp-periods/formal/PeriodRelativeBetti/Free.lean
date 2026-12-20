module

public import PeriodRelativeBetti.Scalars
public import Mathlib.LinearAlgebra.Finsupp.Span

@[expose] public section

/-!
# Relative singular chains are free on simplices outside the subspace
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits Set Opposite
open scoped Simplicial Classical

namespace Relative

variable (P : SSetPair.{0}) (R : Type) [CommRing R] (n : ℕ)

abbrev base := ModuleCat.of R R
abbrev complex := P.chainComplex (base R)
abbrev total := (P.right.chainComplex (base R)).X n
abbrev project := (P.chainComplexπ (base R)).f n
abbrev points := P.right.obj (op ⦋n⦌)
abbrev outside := {x : points P n // x ∉ range (P.hom.app (op ⦋n⦌))}
abbrev vectors := outside P n →₀ R

def generator (x : points P n) : base R ⟶ (complex P R).X n :=
  P.right.ιChainComplex x ≫ project P R n

theorem killed {x : points P n} (h : x ∈ range (P.hom.app (op ⦋n⦌))) : generator P R n x = 0 := by
  obtain ⟨y,rfl⟩ := h
  unfold generator project
  rw [← SSet.ι_chainComplexMap_f,Category.assoc,P.chainComplex_condition_f,comp_zero]

def encode : vectors P R n →ₗ[R] (complex P R).X n :=
  Finsupp.linearCombination R fun i => generator P R n i.val (1:R)

def select (x : points P n) : base R ⟶ ModuleCat.of R (vectors P R n) :=
  if h : x ∈ range (P.hom.app (op ⦋n⦌)) then 0 else
    ModuleCat.ofHom (Finsupp.lsingle (⟨x,h⟩ : outside P n))

def decode : total P R n ⟶ ModuleCat.of R (vectors P R n) := Sigma.desc (select P R n)

theorem selected (x : points P n) : P.right.ιChainComplex x ≫ decode P R n = select P R n x :=
  Sigma.ι_comp_desc _ _

theorem removed : (SSet.chainComplexMap P.hom (base R)).f n ≫ decode P R n = 0 := by
  refine SSet.chainComplex_hom_ext fun i => ?_
  rw [← Category.assoc,SSet.ι_chainComplexMap_f,comp_zero]
  change P.right.ιChainComplex (P.hom.app _ i) ≫ decode P R n = 0
  rw [selected,select,dite_eq_left (mem_range_self i)]

def retract : (complex P R).X n ⟶ ModuleCat.of R (vectors P R n) :=
  (P.isColimitCokernelCoforkChainComplexX (base R) n).desc (CokernelCofork.ofπ (decode P R n) (removed P R n))

theorem factored : project P R n ≫ retract P R n = decode P R n :=
  Cofork.IsColimit.π_desc (P.isColimitCokernelCoforkChainComplexX (base R) n)

theorem recovered (x : points P n) : generator P R n x ≫ retract P R n = select P R n x := by
  rw [generator,Category.assoc,factored,selected]

theorem encoded (i : outside P n) (r : R) : encode P R n (Finsupp.single i r) = generator P R n i.val r := by
  rw [encode,Finsupp.linearCombination_single]
  exact (map_smul (generator P R n i.val).hom r 1).symm.trans (by simp)

theorem left : Function.LeftInverse (retract P R n) (encode P R n) := by
  have h : (retract P R n).hom.comp (encode P R n) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro i r
    rw [LinearMap.comp_apply,encoded]
    have e := recovered P R n i.val
    rw [select,dite_eq_right i.property] at e
    exact ConcreteCategory.congr_hom e r
  exact LinearMap.congr_fun h

theorem right : Function.RightInverse (retract P R n) (encode P R n) := by
  have h : retract P R n ≫ ModuleCat.ofHom (encode P R n) = 𝟙 _ := by
    rw [← cancel_epi (project P R n),← Category.assoc,factored,Category.comp_id]
    refine SSet.chainComplex_hom_ext fun i => ?_
    rw [← Category.assoc,selected,select]
    change _ = generator P R n i
    split
    · rename_i hi
      rw [zero_comp,killed P R n hi]
    · rename_i hi
      exact ModuleCat.hom_ext (LinearMap.ext (encoded P R n ⟨i,hi⟩))
  exact ConcreteCategory.congr_hom h

def equivalence : vectors P R n ≃ₗ[R] (complex P R).X n :=
  LinearEquiv.ofBijective (encode P R n) ⟨(left P R n).injective,(right P R n).surjective⟩

theorem free : Module.Free R ((complex P R).X n) := Module.Free.of_equiv (equivalence P R n)

end Relative

end SharpPeriods.RelativeBetti
