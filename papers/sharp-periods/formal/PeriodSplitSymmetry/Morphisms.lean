module

public import PeriodSplitSymmetry.Kernel

@[expose] public section

/-!
# Rational weight projections preserve all substructures and intertwine all mixed morphisms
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

open MixedSubobjects (ofMixed mixed)
variable {g : V →ₗ[ℂ] U} {k : ℤ} {p : Module.End ℂ V} {q : Module.End ℂ U}
  (a : Good M (M.W k) p) (b : Good R (R.W k) q) (h : M.Maps R g)
include a in
theorem stable {A : Submodule ℂ V} (s : (ofMixed M).Sub A) : MapsTo p A A := by
  obtain ⟨n,t⟩ := M.ends.1
  have w := (mixed (a.maps M k)).joint (MixedSubobjects.finite M) s k false n
  rw [mul_zero,sub_zero,sub_zero] at w
  change (M.F n ⊓ (M.W k ⊓ A)).map p=M.F n ⊓ (M.W k ⊓ A.map p) at w
  rw [t,top_inf_eq,top_inf_eq] at w
  intro x u
  have e : p x∈M.W k⊓A.map p := ⟨a.1.hits x,x,u,rfl⟩
  rw [←w] at e
  obtain ⟨y,v,r⟩ := e
  rw [←r,a.1.fixes y v.1]
  exact v.2

include a b h in
theorem natural : g.comp p=q.comp g := by
  have u := subtract (DeligneTransport.comp M (a.maps M k) h) (DeligneTransport.comp R h (b.maps R k))
  ext x
  let d := g.comp p-q.comp g
  have t : d x∈R.W k⊓d.range := ⟨(R.W k).sub_mem (h.weight k (a.1.hits x)) (b.1.hits _),x,rfl⟩
  rw [←(u.strict k).2] at t
  obtain ⟨y,v,c⟩ := t
  apply sub_eq_zero.mp
  change d x=0
  rw [←c,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    a.1.fixes y v,b.1.fixes _ (h.weight _ v),sub_self]

include h in
theorem rational_lift (x : V) (t : g x∈fractions K) : ∃y∈fractions L,g y=g x := by
  obtain ⟨z,s,v,_⟩ := DeligneEquations.preimage M.full (fun j : Empty => j.elim) (fun j => j.elim)
    R.full g h.rational x t (fun j => j.elim)
  exact ⟨z,s,v⟩


end SharpPeriods.SplitSymmetry
