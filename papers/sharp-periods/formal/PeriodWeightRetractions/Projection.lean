module

public import PeriodWeightRetractions.Rational

@[expose] public section

/-!
# Uniqueness of a rational Hodge retraction onto a weight step
-/

noncomputable section

namespace SharpPeriods.WeightRetractions

open Function Filter Set DeligneGeometry
open scoped Classical Topology
set_option autoImplicit false
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

open SaitoExact (RationalMap)
variable {L : Set V} (M : Mixed L) (k : ℤ)
  {A : Submodule ℂ V} {f g : Module.End ℂ V}
structure Retracts (f : Module.End ℂ V) (A : Submodule ℂ V) : Prop where
  hits : ∀x,f x∈A
  fixes : ∀x∈A,f x=x

def Keeps (f : Module.End ℂ V) (F : ℤ → Submodule ℂ V) := ∀p,MapsTo f (F p) (F p)
def Good (A : Submodule ℂ V) (f : Module.End ℂ V) := Retracts f A ∧ RationalMap f L L ∧ Keeps f M.F
def Split (A : Submodule ℂ V) := ∃ f,Good M A f

theorem Retracts.pure (e : Retracts f (M.W k)) : Keeps f M.W := by
  intro j x v
  rcases le_total k j with h | h
  · exact M.up h (e.hits x)
  rw [e.fixes x (M.up h v)];exact v

theorem Good.maps (s : Good M (M.W k) f) : M.Maps M f := ⟨s.2.1,s.1.pure M k,s.2.2⟩

theorem Good.unique (a : Good M (M.W k) f) (b : Good M (M.W k) g) : f=g := by
  have u := a.maps M k
  have v := b.maps M k
  have t : M.Maps M (f-g) :=
    ⟨fun _ h => sub M.full (u.rational h) (v.rational h),
      fun i _ h => (M.W i).sub_mem (u.weight i h) (v.weight i h),
      fun i _ h => (M.F i).sub_mem (u.hodge i h) (v.hodge i h)⟩
  ext x
  have s : (f-g) x∈M.W k ⊓ (f-g).range :=
    ⟨(M.W k).sub_mem (a.1.hits x) (b.1.hits x),x,rfl⟩
  rw [←(t.strict k).2] at s
  obtain ⟨y,h,e⟩ := s
  exact sub_eq_zero.mp (show (f-g) x=0 by rw [←e,LinearMap.sub_apply,a.1.fixes y h,b.1.fixes y h,sub_self])

theorem split_top : Split M ⊤ := ⟨LinearMap.id,⟨fun _ => Submodule.mem_top,fun _ _ => rfl⟩,
  fun _ h => RationalHodge.integral _ h,fun _ _ h => h⟩
theorem split_bot : Split M ⊥ := ⟨0,⟨fun _ => rfl,fun _ h => h.symm⟩,
  fun x h => by
    change (0:V)∈RationalHodge.fractions L
    rw [←sub_self x]
    exact sub M.full (RationalHodge.integral _ h) (RationalHodge.integral _ h),
  fun p _ _ => (M.F p).zero_mem⟩


end SharpPeriods.WeightRetractions
