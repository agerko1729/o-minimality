module

public import PeriodFormalConnection.Intrinsic
public import PeriodAffineRings.AffineClass
public import PeriodGeometry.Directions

@[expose] public section

/-! # Coordinates and their dual derivations -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation

open KaehlerDifferential

variable {K : Type} [CommRing K] [Algebra ℂ K] {ι : Type} (t : ι → K) (d : ι → Derivation ℂ K K)

structure Coordinates : Prop where
  dual : ∀ i j, d i (t j) = if i = j then 1 else 0
  span : Submodule.span K (range (fun j => D ℂ K (t j))) = ⊤

namespace Coordinates

variable {t d} (hc : Coordinates t d)

include hc in
theorem separates {N : Type} [AddCommGroup N] [Module ℂ N] [Module K N] [IsScalarTower ℂ K N]
    {u v : Derivation ℂ K N} (h : ∀ j, u (t j) = v (t j)) : u = v := by
  have he : u.liftKaehlerDifferential = v.liftKaehlerDifferential := by
    refine LinearMap.ext_on hc.span ?_
    rintro _ ⟨j,rfl⟩
    simp only [Derivation.liftKaehlerDifferential_comp_D,h]
  apply Derivation.ext
  intro c
  exact (u.liftKaehlerDifferential_comp_D c).symm.trans
    (he ▸ v.liftKaehlerDifferential_comp_D c)

def commutator (u v : Derivation ℂ K K) : Derivation ℂ K K :=
  Derivation.mk' (u.toLinearMap.comp v.toLinearMap - v.toLinearMap.comp u.toLinearMap) fun a b => by
    change u (v (a*b)) - v (u (a*b)) = a * (u (v b) - v (u b)) + b * (u (v a) - v (u a))
    simp only [Derivation.leibniz,smul_eq_mul,map_add]
    ring

include hc in
theorem commute (i j : ι) (a : K) : d i (d j a) = d j (d i a) := by
  have h : commutator (d i) (d j) = 0 := by
    refine hc.separates fun l => ?_
    change d i (d j (t l)) - d j (d i (t l)) = 0
    rw [hc.dual,hc.dual]
    split <;> split <;> simp
  exact sub_eq_zero.mp (congrArg (fun D : Derivation ℂ K K => D a) h)

variable (p : K →ₐ[ℂ] ℂ) (v : K → ℂ) (hb : ∀ c, v (algebraMap ℂ K c) = 0)
    (ha : ∀ a b, v (a+b) = v a + v b) (hm : ∀ a b, v (a*b) = p a * v b + p b * v a)

def slope : letI := p.toRingHom.toAlgebra
    Derivation ℂ K ℂ := by
  let _ := p.toRingHom.toAlgebra
  refine Derivation.mk' { toFun := v, map_add' := ha, map_smul' := ?_ } hm
  intro c b
  rw [Algebra.smul_def,hm,hb,mul_zero,add_zero,p.commutes]
  rfl

include hc hb ha hm in
theorem tangent (i : ι) (hz : ∀ j, j ≠ i → v (t j) = 0) (b : K) :
    v b = p (d i b) * v (t i) := by
  let _ := p.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ K ℂ := IsScalarTower.of_algebraMap_eq fun a => (p.commutes a).symm
  let u := slope p v hb ha hm
  let w := slope p (fun c => p (d i c) * v (t i))
    (by intro a; simp)
    (by intro a b; rw [map_add,map_add,add_mul])
    (by intro a b; simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul];ring)
  have h : u = w := by
    refine hc.separates fun j => ?_
    change v (t j) = p (d i (t j)) * v (t i)
    rw [hc.dual]
    by_cases e : i = j
    · simp [e]
    · simp [e,hz _ (Ne.symm e)]
  exact congrArg (fun D : Derivation ℂ K ℂ => D b) h

end Coordinates

end SharpPeriods.Variation


end

/-! # Zero curvature in a list of independent cohomology classes -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation

open FormalConnection

variable {K Y : Type} [CommRing K] [Algebra ℂ K] [AddCommGroup Y] [Module K Y]
    {ι κ : Type} [Fintype κ] (F : FormalConnection.Flat K Y)
    (d : ι → Derivation ℂ K K) (M : ι → κ → κ → K) (w : κ → Y)

def System := ∀ i j, F.apply (d i) (w j) = ∑ a,M i j a • w a

def curvature := ∀ i j a b, d i (M j a b) + ∑ c,M j a c * M i c b =
  d j (M i a b) + ∑ c,M i a c * M j c b

variable {F d M w} {t : ι → K} (hc : Coordinates t d) (h : System F d M w)

namespace System

include h in
theorem twice (i j : ι) (a : κ) :
    F.apply (d i) (F.apply (d j) (w a)) = ∑ b,(d i (M j a b) + ∑ c,M j a c * M i c b) • w b := by
  simp only [h i,h j,map_sum,F.leibniz,Finset.smul_sum,smul_smul,add_smul,Finset.sum_smul,Finset.sum_add_distrib]
  rw [Finset.sum_comm]

include hc h in
theorem flat (hw : LinearIndependent K w) : curvature d M := by
  intro i j a b
  have he := F.bracket (d i) (d j) 0 (fun x => (sub_eq_zero.mpr (hc.commute i j x)).symm) (w a)
  rw [map_zero,AddMonoidHom.zero_apply,h.twice,h.twice] at he
  simp only [← Finset.sum_sub_distrib,← sub_smul] at he
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hw _ he.symm b)

end System

variable (F d) (e : Module.Basis κ K Y)

def matrix (i : ι) (a b : κ) := e.repr (F.apply (d i) (e a)) b

theorem basis_system : System F d (matrix F d e) e :=
  fun i a => (e.sum_repr (F.apply (d i) (e a))).symm

end SharpPeriods.Variation


end

/-! # Coordinates of a complex point -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Sheet

variable {K : Type} [CommRing K] [Algebra ℂ K] {l : ℕ}

def column (B : Affine K) (U : Set B.Ambient) (t : Fin l → K) (a : Fin l) :=
  ∀ j, j ≠ a → ∀ x ∈ U, ∀ y ∈ U, B.value (t j) x = B.value (t j) y

variable (B : Affine K) (t : Fin l → K)

def position (s : B.Ambient) : Space l := fun j => B.value (t j) s

theorem smooth_position : ContDiff ℝ 2 (position B t) :=
  contDiff_pi.mpr fun _ => (B.polynomial _).smooth

end SharpPeriods.Variation.Sheet
