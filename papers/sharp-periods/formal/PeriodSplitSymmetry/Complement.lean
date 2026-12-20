module

public import PeriodSaitoSplit
public import PeriodDeligneTransport

@[expose] public section

/-!
# A weight cut that is the kernel of a mixed endomorphism has a complementary image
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

variable {f : Module.End ℂ V} (h : M.Maps M f) {k : ℤ} (e : f.ker=M.W k)
theorem extend {a : V →ₗ[ℂ] U} (s : RationalMap a L K) : MapsTo a (fractions L) (fractions K) := by
  rintro x ⟨n,b,p⟩
  obtain ⟨m,c,t⟩ := s p
  exact ⟨n*m,mul_pos b c,by rw [mul_nsmul,←map_nsmul a]; exact t⟩

theorem subtract {g : V →ₗ[ℂ] U} {h : V →ₗ[ℂ] U} (s : M.Maps R g) (t : M.Maps R h) :
    M.Maps R (g-h) :=
  ⟨fun _ a => WeightRetractions.sub R.full (s.rational a) (t.rational a),
    fun i _ a => (R.W i).sub_mem (s.weight i a) (t.weight i a),
    fun p _ a => (R.F p).sub_mem (s.hodge p a) (t.hodge p a)⟩

theorem identity (N : Mixed L) : N.Maps N LinearMap.id := ⟨RationalHodge.integral _,fun _ _ b => b,fun _ _ b => b⟩

include h e
theorem complement : IsCompl f.ker f.range := by
  obtain ⟨_,D,_⟩ := M.full
  have : FiniteDimensional ℂ V := D.finiteDimensional
  apply (Submodule.isCompl_iff_disjoint _ _ (by rw [add_comm,LinearMap.finrank_range_add_finrank_ker])).mpr
  apply disjoint_iff_inf_le.mpr
  rw [e,←(h.strict k).2,←e]
  exact fun _ ⟨_,v,t⟩ => t ▸ v

abbrev π := f.ker.projection f.range (complement h e)

theorem retraction : Retracts (π h e) (M.W k) := by
  rw [←e]
  exact ⟨Submodule.projection_apply_mem _,fun x u => Submodule.projection_apply_left _ ⟨x,u⟩⟩

theorem equation (x : V) : ∃y,f (f y)=f x := by
  obtain ⟨y,a⟩ := Submodule.sub_projection_mem (complement h e) x
  have s : f (π h e x)=0 := Submodule.projection_apply_mem (complement h e) x
  exact ⟨y,by rw [a,map_sub,s,sub_zero]⟩

theorem solution {x y : V} (s : f (f y)=f x) : π h e x=x-f y := by
  have t : x-f y∈f.ker := by change f (x-f y)=0;rw [map_sub,s,sub_self]
  have a := (retraction h e).fixes _ (e ▸ t)
  have b : π h e (f y)=0 := Submodule.projection_apply_right (complement h e) ⟨_,y,rfl⟩
  rwa [map_sub,b,sub_zero] at a


end SharpPeriods.SplitSymmetry
