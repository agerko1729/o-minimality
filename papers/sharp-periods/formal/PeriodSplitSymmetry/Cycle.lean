module

public import PeriodSplitSymmetry.Kernel
public import PeriodDelignePairWeights
public import PeriodDeligneExceptional

@[expose] public section

/-!
# Endomorphisms fixing the relative locus are identity on the kernel of forgetting it
-/

noncomputable section

namespace SharpPeriods.SplitSymmetry

open Function Set CategoryTheory AlgebraicGeometry
open WeightRetractions (Retracts Good Keeps Split)
open DeligneGeometry (Mixed)
open RationalHodge (Agrees fractions)
open SaitoExact (RationalMap)
open scoped Classical Topology Schemes
set_option autoImplicit false
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {L : Set V} {K : Set U} {M : Mixed L} {R : Mixed K}

open Cycles.Transport (pair pair_ext singular)
open Cycles.Chains (IsCycle Chain mapping underlying boundary within supports Represents)
open DelignePairWeights (forget)
open RelativeBetti (pull Cohomology)
variable {X : TopCat.{0}} {A : Set X} (f : pair A ⟶ pair A) (n : ℕ)
def Marks := ∀ x∈A, underlying f x=x
variable (s : Marks f)
include s
theorem cycle (v : Chain X n) (a : IsCycle A n v) :
    IsCycle ∅ n (mapping (underlying f) n v-v) := by
  cases n with
  | zero => trivial
  | succ k =>
    change boundary X k _ ∈ supports _
    rw [map_sub,Cycles.Chains.boundary_mapping]
    have e : mapping (underlying f) k (boundary X k v)=boundary X k v := by
      refine (Finsupp.mapDomain_congr (g:=id) ?_).trans Finsupp.mapDomain_id
      intro t ht
      have w : t ∈ within A k := (Finsupp.mem_supported ℂ _).mp a ht
      ext y
      exact s _ (w y)
    rw [e,sub_self];exact Submodule.zero_mem _

theorem on_boundary (x : Cohomology (pair A) n) (a : x∈(DelignePairWeights.pull A n).ker) : pull n f x=x := by
  ext z
  obtain ⟨v,h⟩ := Cycles.Chains.representative _ _ z
  obtain ⟨w,b⟩ := (cycle f n s v h.isCycle).represents
  have t : Represents A n (mapping (underlying f) n v-v) ((singular n).map f z-z) := by
    unfold Represents
    rw [map_sub,map_sub,h.map f,h]
  have u := DelignePairWeights.same A b
  have j : Injective (Cycles.Chains.image A n) :=
    (ModuleCat.mono_iff_injective ((Cycles.Chains.relative A).homologyι n)).mp inferInstance
  apply sub_eq_zero.mp
  change x ((singular n).map f z)-x z=0
  rw [←map_sub,j (t.symm.trans u)]
  exact LinearMap.congr_fun a w


end SharpPeriods.SplitSymmetry
