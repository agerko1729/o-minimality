module

public import PeriodDeligneEndpoints
public import PeriodDeligneCupLine
public import PeriodFiniteHodge.TypeZero

@[expose] public section

/-! # Integral coordinates on the bottom weight quotient -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneEndpointsForm
open CategoryTheory DeligneEndpoints DeligneLayers RationalHodge
open Cycles.Transport (pair)
open DeligneCupLine (MixedAt)
open FiniteHodge
open scoped ComplexOrder
variable {X:TopCat.{0}} {U:Set X} (M:MixedAt U) (e:DeligneEffective.Effective M)
  (d:M.W 0=K U) (h:Connected U)

abbrev Zero := Layer (RelativeBetti.lattice (pair U) 1) (M.W (-1)) (M.W 0) M.F 0
abbrev Bottom := grade (M.W (-1)) (M.W 0)
def readW := (read U h).comp (Submodule.inclusion d.le)
include e in
theorem vanishes : low (M.W (-1)) (M.W 0) ≤ (readW M d h).ker := by
  intro x hx
  change x.val∈M.W (-1) at hx
  rw [e.negative] at hx
  change readW M d h x=0
  rw [show x=0 from Subtype.ext hx,map_zero]
def readQ : Bottom M →ₗ[ℂ] (U×U→ℂ) :=
  (low (M.W (-1)) (M.W 0)).liftQ (readW M d h) (vanishes M e d h)
theorem formula (x:M.W 0) :
    readQ M e d h (projection (M.W (-1)) (M.W 0) x)=read U h (Submodule.inclusion d.le x) := rfl
theorem separates : Injective (readQ M e d h) := by
  intro a b t
  obtain ⟨a,rfl⟩ := (low (M.W (-1)) (M.W 0)).mkQ_surjective a
  obtain ⟨b,rfl⟩ := (low (M.W (-1)) (M.W 0)).mkQ_surjective b
  rw [formula,formula] at t
  exact congrArg _ (Subtype.ext (congrArg (fun u:K U => u.val) (DeligneEndpoints.injective U h t)))
theorem integral (v:Bottom M) (t:v∈graded (M.W (-1)) (M.W 0) (RelativeBetti.lattice (pair U) 1))
    (a:U×U) : readQ M e d h v a ∈ ZC := by
  obtain ⟨v,hv,rfl⟩ := t
  exact DeligneEndpoints.integral U h (Submodule.inclusion d.le v) hv a

theorem positive {V I:Type} [AddCommGroup V] [Module ℂ V] {L:Set V} [Fintype I]
    (s:Hodge.Full L) (f:V→ₗ[ℂ](I→ℂ)) (hi:Injective f)
    (fi:∀v∈L,∀i,f v i∈ZC) : Positive s (FiniteHodge.pull (dotProductBilin ℂ ℂ) f) where
  symmetric a b := dotProduct_comm _ _
  positive a ha := by
    have c (i:I) : cc.comp ((LinearMap.proj i).comp f)=((LinearMap.proj i).comp f).comp (conjugate s) := by
      refine determines s fun v hv => ?_
      obtain ⟨k,hk⟩ := fi v hv i
      change (k:ℂ)=f v i at hk
      change star (f v i)=f (conjugate s v) i
      rw [conjugate_mem s v hv,←hk,star_intCast]
    have v : f (conjugate s a)=star (f a) := funext fun i => (DFunLike.congr_fun (c i) a).symm
    change 0<dotProduct (f a) (f (conjugate s a))
    rw [v,dotProduct_comm]
    exact Matrix.dotProduct_star_self_pos_iff.mpr (fun t => ha (hi (t.trans (map_zero f).symm)))
  integral a ha b hb := by
    refine ZC.sum_mem fun i _ => ?_
    obtain ⟨k,hk⟩ := fi a ha i
    obtain ⟨l,hl⟩ := fi b hb i
    exact ⟨k*l,(Int.cast_mul ..).trans (congrArg₂ (· * ·) hk hl)⟩

end SharpPeriods.DeligneEndpointsForm


end

/-! ## The weight-zero form on ordered marked pairs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneEndpointsForm
open CategoryTheory DeligneEndpoints DeligneLayers RationalHodge
open Cycles.Transport (pair)
open DeligneCupLine (MixedAt)
open FiniteHodge
open scoped ComplexOrder
variable {X:TopCat.{0}} {U:Set X} (M:MixedAt U) (e:DeligneEffective.Effective M)
  (d:M.W 0=K U) (h:Connected U)

theorem weightZero {V:Type} [AddCommGroup V] [Module ℂ V] (D:Hodge.Decomposition.Pure V 0)
    (i:Fin (0+1)) : D.H i = ⊤ := by
  apply top_unique
  rw [←D.spans]
  apply iSup_le
  intro j
  rw [show j=i by apply Fin.ext;omega]
def layer [Fintype U] : Zero M := by
  let c := (DeligneLayers.construct M e 0 (DeligneGradedPolarization.neutral M e)).some
  let s := positive c.full (readQ M e d h) (separates M e d h) (integral M e d h)
  refine ⟨c.full,FiniteHodge.pure s,rfl,s.integral,fun p => (c.steps p).trans ?_⟩
  simp only [Hodge.Decomposition.Pure.tail,weightZero]
theorem computes [Fintype U] (a b:Bottom M) :
    (layer M e d h).H.B a b=∑i,readQ M e d h a i*readQ M e d h b i := rfl

structure Claims : Prop where
  construction : ∀{X:TopCat.{0}} {U:Set X} [Fintype U] (M:MixedAt U) (e:DeligneEffective.Effective M)
    (d:M.W 0=K U) (h:Connected U),Injective (readQ M e d h) ∧ ∀a b,
      (layer M e d h).H.B a b=∑i,readQ M e d h a i*readQ M e d h b i
theorem verified : Claims where
  construction M e d h := ⟨separates M e d h,computes M e d h⟩
end SharpPeriods.DeligneEndpointsForm
