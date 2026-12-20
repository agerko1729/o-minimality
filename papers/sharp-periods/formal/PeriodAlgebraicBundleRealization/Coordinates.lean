module

public import PeriodAlgebraicBundleRealization.Operator
public import PeriodSmoothBase.Smooth

@[expose] public section

/-! # Realizing fraction-field coordinates on a principal open -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRealization

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleSheet
namespace Coordinates
variable {n m : ℕ} (D : Coframe.Coordinates ℂ K (Fin n)) (E : Coframe.Coordinates ℂ L (Fin m))
    (u : K →ₐ[ℂ] L)

structure Lifted where
  mono : Injective u
  x : Fin m → K
  y : Fin m → Fin n → K
  position : ∀ i,u (x i) = E.x i
  velocity : ∀ i j,u (y i j) = (E.frame i).op (u (D.x j))
  z : Fin n → Derivation ℂ L L
  dual : ∀ i j,z i (u (D.x j)) = if i=j then 1 else 0

def cross (δ : Derivation ℂ L L) : Spread.Cross u.toRingHom where
  op := δ.toLinearMap.toAddMonoidHom.comp u.toRingHom.toAddMonoidHom
  product a b := by
    change δ (u (a*b)) = δ (u a)*u b + u a*δ (u b)
    rw [map_mul,δ.leibniz,smul_eq_mul,smul_eq_mul,mul_comm (u b),add_comm]
theorem expansion (δ : Derivation ℂ L L) (a) :
    δ (u a) = ∑ j,δ (u (D.x j))*u ((D.frame j).op a) :=
  D.chain (cross u δ) (fun c => (congrArg δ (u.commutes c)).trans (δ.map_algebraMap c)) a

namespace Lifted
variable {D E u} (H : Lifted D E u)
def d (i : Fin m) : Derivation ℂ K K := ∑ j,H.y i j • D.component j
theorem applies (i a) : H.d i a = ∑ j,H.y i j * (D.frame j).op a := by
  let b : Derivation ℂ K K →+ K := {toFun := fun τ => τ a,map_add' := fun _ _ => rfl,map_zero' := rfl}
  exact map_sum b _ _
theorem derivative (i a) : u (H.d i a) = (E.frame i).op (u a) := by
  rw [applies]
  simp only [map_sum,map_mul,H.velocity]
  exact (expansion D u (E.component i) a).symm
theorem original (j a) : H.z j (u a) = u ((D.frame j).op a) := by
  rw [expansion D];simp [H.dual]
theorem expresses (j a) : (D.frame j).op a = ∑ i,H.d i a * (D.frame j).op (H.x i) := by
  apply H.mono
  simp only [map_sum,map_mul,H.derivative,← H.original,H.position]
  exact E.rule (H.z j) _

theorem unique {N : Type} [CommRing N] {f : K →+* N} (U : Spread.Cross f)
    (hb : ∀ c,U.op (algebraMap ℂ K c)=0) (hx : ∀ i,U.op (H.x i)=0) (a : K) : U.op a = 0 := by
  rw [D.chain U hb a]
  simp only [H.expresses _ a,map_sum,map_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [mul_left_comm _ (f (H.d i a)),← Finset.mul_sum,← D.chain U hb,hx,mul_zero]
def coordinate : Coframe.Coordinates ℂ K (Fin m) where
  frame i := ⟨(H.d i).toLinearMap.toAddMonoidHom,by
    intro a b;change H.d i (a*b) = H.d i a*b+a*H.d i b
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b,add_comm]⟩
  x := H.x
  commute i j a := H.mono (by
    change u (H.d i (H.d j a)) = u (H.d j (H.d i a))
    simp only [H.derivative]; exact E.commute i j _)
  base i := (H.d i).map_algebraMap
  dual i j := H.mono (by
    change u (H.d i (H.x j)) = _
    by_cases h : i=j <;> simp [H.derivative,H.position,E.dual,h])
  unique U V e b a := sub_eq_zero.mp (H.unique (U.diff V) (fun i => sub_eq_zero.mpr (e i))
    (fun j => sub_eq_zero.mpr (b j)) a)
end Lifted
end Coordinates

end SharpPeriods.AlgebraicBundleRealization


end

/-! ## Uniform localization of a finite coordinate tuple -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRealization

open AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut
open Subcover
variable {K L : Type} [CommRing K] [IsDomain K] [Algebra ℂ K]
    [Field L] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L] [IsFractionRing K L]
namespace Coordinates
variable (L) {a : K} (ha : a ≠ 0)
def field : Loc a →ₐ[ℂ] L :=
  IsLocalization.Away.liftAlgHom a (show IsUnit ((Open.base L) a) from isUnit_iff_ne_zero.mpr
    (fun h => ha (IsFractionRing.injective K L (h.trans (map_zero _).symm))))
omit [IsDomain K] in
theorem eval (x : K) : field L ha (algebraMap K (Loc a) x) = algebraMap K L x :=
  IsLocalization.Away.lift_eq a (isUnit_iff_ne_zero.mpr (fun h => ha (IsFractionRing.injective K L (h.trans (map_zero _).symm)))) x
omit [IsDomain K] in
theorem injective : Injective (field L ha) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨⟨z,t⟩,hz⟩ := IsLocalization.surj (Submonoid.powers a) v
  have e : z=0 := by
    apply IsFractionRing.injective K L;rw [← eval L ha,← hz,map_mul,hv,zero_mul,map_zero]
  exact (IsLocalization.map_units (Loc a) t).mul_left_eq_zero.mp (hz.trans (e ▸ map_zero _))

theorem uniform {I : Type} [Fintype I] (v : I → L) :
    ∃ (a : K) (ha : a ≠ 0) (u : I → Loc a),∀ i,field L ha (u i)=v i := by
  choose x y hy he using fun i => IsFractionRing.div_surjective K (v i)
  let a := ∏ i,y i
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (hy i)
  let f := algebraMap K (Loc a)
  have hu (i) : IsUnit (f (y i)) := IsLocalization.Away.isUnit_of_dvd a (Finset.dvd_prod_of_mem y (Finset.mem_univ i))
  choose z hz using fun i => isUnit_iff_exists_inv.mp (hu i)
  refine ⟨a,ha,fun i => f (x i)*z i,fun i => ?_⟩
  have hb := congrArg (field L ha) (hz i)
  rw [map_mul,eval,map_one] at hb
  rw [map_mul,eval,← he,div_eq_mul_inv,eq_inv_of_mul_eq_one_right hb]

variable {L} {n m : ℕ} (D : Coframe.Coordinates ℂ K (Fin n)) (E : Coframe.Coordinates ℂ L (Fin m))
abbrev old (a : K) := AlgebraicBundleResidue.Coordinates.localized D (Open.base (Loc a))
    (AlgebraicBundleResidue.Coordinates.away K (Loc a) a)
omit [IsDomain K] in
theorem original (j) : field L ha ((old D a).x j) = algebraMap K L (D.x j) := eval L ha _
theorem principal : ∃ (a : K) (ha : a ≠ 0),Nonempty (Lifted (old D a) E (field L ha)) := by
  let f : Fin m ⊕ Fin m × Fin n → L := Sum.elim E.x (fun p => (E.frame p.1).op (algebraMap K L (D.x p.2)))
  obtain ⟨a,ha,v,hv⟩ := uniform (K := K) L f
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors K)
  refine ⟨a,ha,injective L ha,fun i => v (.inl i),fun i j => v (.inr (i,j)),
    fun i => hv (.inl i),fun i j => ?_,fun j => Variation.Localization.prolong K L (D.component j),?_⟩
  · rw [original];exact hv (.inr (i,j))
  intro i j
  rw [original]
  have he := Variation.Localization.related K L (D.component i) (D.x j)
  change _ = algebraMap K L ((D.frame i).op (D.x j)) at he
  rw [D.dual] at he
  by_cases e : i=j <;> simpa [e] using he
end Coordinates

end SharpPeriods.AlgebraicBundleRealization
