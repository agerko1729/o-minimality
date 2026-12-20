module

public import PeriodMixedFlags.Extension

@[expose] public section

/-!
# Zariski local constancy of the dimension of an algebraic flag
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedFlags

open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison MixedComparison
open HodgeWeights (Flag Realizes fibers)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (W T : Flag P)
  {x : Schemes.Point S} {U V' : S.left.Opens}

theorem finite (P : Pair S) (x : Schemes.Point S) : FiniteDimensional ℂ (V P x) := by
  obtain ⟨r,b,_⟩ := P.lattice.full x
  exact FiniteDimensional.of_surjective b.toLinearMap b.surjective

abbrev rank (W : Flag P) (x : Schemes.Point S) := Module.finrank ℂ (W x)

def near (x : Schemes.Point S) := Filter.comap Schemes.origin (𝓝 (Schemes.origin x))

omit [Smooth S.hom] in
theorem within (h : Schemes.origin x ∈ U) : ∀ᶠ y in near x,Schemes.origin y ∈ U :=
  tendsto_comap.eventually (U.isOpen.eventually_mem h)

omit [Smooth S.hom] in
theorem area {Q : Schemes.Point S → Prop} (h : ∀ᶠ y in near x,Q y) :
    ∃ U : S.left.Opens,Schemes.origin x ∈ U ∧ ∀ y,Schemes.origin y ∈ U → Q y := by
  obtain ⟨K,hK,h⟩ := Filter.mem_comap.mp h
  obtain ⟨O,ho,hh,hx⟩ := mem_nhds_iff.mp hK
  exact ⟨⟨O,hh⟩,hx,fun y hy => h (ho hy)⟩

def Constant (W : Flag P) := ∀ x,∀ᶠ y in near x,rank W y = rank W x

theorem locally_constant (h : HodgeFlags.Step D W) : Constant W := by
  obtain ⟨Y,hy⟩ := (HodgeFlags.criterion D W).mp h
  intro x
  obtain ⟨C,hx,⟨E⟩⟩ := Flat.joint D.M Y.N x
  have he (y : Schemes.Point S) (h : y ∈ Op.locus C.U) : rank W y = E.r := by
    rw [rank,← hy y]
    exact Map.Frame.rank Y.i y D.identify E h Y.split
  filter_upwards [within (show Schemes.origin x ∈ C.U.val from hx)] with y hy
  exact (he y hy).trans (he x hx).symm

theorem formula (x : Schemes.Point S) :
    rank (W ⊔ T) x + rank (W ⊓ T) x = rank W x + rank T x := by
  have := finite P x
  exact Submodule.finrank_sup_add_finrank_inf_eq _ _

end SharpPeriods.MixedFlags
