module

public import PeriodSmoothBase.Smooth
public import PeriodSpecializationRelative.Theorem

@[expose] public section

/-!
# Differentiation before and after a formally étale map
-/

namespace SharpPeriods.SpecializationBaseChange

open Set Function SpecializationRelative

set_option autoImplicit false

noncomputable section

/-!
## Change of scalars on finite jets
-/

section ba

variable {R S T : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
  [CommRing T] [Algebra ℂ T] (f : R →ₐ[ℂ] S) (g : R)

def push : Jet R →+ Jet S := Finsupp.mapRange.addMonoidHom f.toAddMonoidHom
theorem pushed (v : Jet R) (j : ℕ) : push f v j = f (v j) := rfl
theorem compose (p : S →ₐ[ℂ] T) (v : Jet R) : push p (push f v) = push (p.comp f) v :=
  Finsupp.ext fun _ => rfl

theorem pushed_smul (r : R) (v : Jet R) : push f (r • v) = f r • push f v :=
  Finsupp.ext fun _ => map_mul f _ _

theorem pushed_up (v : Jet R) : up S S (push f v) = push f (up R R v) := by
  ext j
  cases j with
  | zero => rw [pushed,up_zero,up_zero,map_zero]
  | succ j => rw [pushed,up_next,up_next,pushed]

theorem pushed_target (v : Jet R) : target S (f g) (push f v) = push f (target R g v) := by
  ext j
  simp only [target_at,pushed,smul_eq_mul,map_mul,map_sub,map_natCast]

theorem pushed_euler (v : Jet R) : euler S (f g) (push f v) = push f (euler R g v) := by
  simp only [euler,Module.End.mul_apply,pushed_target,pushed_up]

theorem pushed_nil (a : ℚ) (k : ℕ) (v : Jet R) :
    (step S (f g) a ^ k) (push f v) = push f ((step R g a ^ k) v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih]
    simp only [step,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
      map_sub,pushed_smul,AlgHom.commutes,pushed_euler]

def pull (U : Submodule S (Jet S)) : Submodule R (Jet R) where
  carrier := {v | push f v ∈ U}
  zero_mem' := by rw [Set.mem_ofPred_eq,map_zero];exact U.zero_mem
  add_mem' h k := by rw [Set.mem_ofPred_eq,map_add];exact U.add_mem h k
  smul_mem' c _ h := by rw [Set.mem_ofPred_eq,pushed_smul];exact U.smul_mem _ h

def expand (U : Submodule R (Jet R)) := Submodule.span S (push f '' (U : Set (Jet R)))

theorem pair (U : Submodule R (Jet R)) (V : Submodule S (Jet S)) : expand f U ≤ V ↔ U ≤ pull f V :=
  Submodule.span_le.trans image_subset_iff

theorem lift {U : Submodule R (Jet R)} {v : Jet R} (h : v ∈ U) : push f v ∈ expand f U :=
  Submodule.subset_span ⟨v,h,rfl⟩

theorem expanded (p : S →ₐ[ℂ] T) (U : Submodule R (Jet R)) :
    expand p (expand f U) = expand (p.comp f) U := by
  apply le_antisymm
  · rw [pair,pair]
    intro v hv
    change push p (push f v) ∈ expand (p.comp f) U
    rw [compose]
    exact lift _ hv
  rw [pair]
  intro v hv
  change push (p.comp f) v ∈ expand p (expand f U)
  rw [← compose]
  exact lift _ (lift _ hv)

end ba

/-!
## Differentiation before and after a formally étale map
-/

section bb

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
  (f : R →ₐ[ℂ] S) (g : R)

theorem fields [Algebra.Smooth ℂ R] (d : Derivation ℂ S S) :
    ∃ (n : ℕ) (δ : Fin n → Derivation ℂ R R) (c : Fin n → S),
      ∀ r, d (f r) = ∑ i,c i * f (δ i r) := by
  let _ := f.toRingHom.toAlgebra
  have _ : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq (fun z => (f.commutes z).symm)
  let D := KaehlerDifferential.D ℂ R
  let E := (d.compAlgebraMap R).liftKaehlerDifferential
  obtain ⟨n,u,hu⟩ := Module.Finite.exists_fin' R (KaehlerDifferential ℂ R)
  obtain ⟨v,hv⟩ := u.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hu)
  let B := Pi.basisFun R (Fin n)
  refine ⟨n,fun i => ((LinearMap.proj i).comp v).compDer D,fun i => E (u (B i)),fun r => ?_⟩
  have ht : u (v (D r)) = D r := LinearMap.congr_fun hv _
  change d (f r) = ∑ i, E (u (B i)) * f (v (D r) i)
  have e : E (D r) = d (f r) := (d.compAlgebraMap R).liftKaehlerDifferential_comp_D r
  conv_lhs => rw [← e,← ht,← B.sum_repr (v (D r))]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def,mul_comm,show B.repr (v (D r)) i = v (D r) i from Pi.basisFun_repr ..]
  rfl

theorem fields_push [Algebra.Smooth ℂ R] (d : Derivation ℂ S S) :
    ∃ (n : ℕ) (δ : Fin n → Derivation ℂ R R) (c : Fin n → S),
      ∀ v,along (scalar S) (f g) d (push f v) = ∑ i,c i • push f (along (scalar R) g (δ i) v) := by
  obtain ⟨n,δ,c,h⟩ := fields f d
  refine ⟨n,δ,c,fun v => ?_⟩
  ext j
  simp only [apply_along,pushed_up,Finsupp.finsetSum_apply,Finsupp.smul_apply,pushed,smul_eq_mul,map_sub,map_mul]
  change d (f (v j)) - d (f g) * _ = ∑ i,c i * (f (δ i (v j)) - f (δ i g) * _)
  rw [h (v j),h g,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem extends_field (h : f.toRingHom.FormallyEtale) (d : Derivation ℂ R R) :
    ∃ e : Derivation ℂ S S,∀ v,along (scalar S) (f g) e (push f v) = push f (along (scalar R) g d v) := by
  let _ := f.toRingHom.toAlgebra
  have _ : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq (fun z => (f.commutes z).symm)
  have _ : Algebra.FormallyEtale R S := h
  let e := Variation.Localization.prolong R S d
  have he (r) : e (f r) = f (d r) := Variation.Localization.related R S d r
  refine ⟨e,fun v => ?_⟩
  ext j
  simp only [apply_along,pushed_up,pushed,smul_eq_mul,map_sub,map_mul]
  change e (f (v j)) - e (f g) * _ = f (d (v j)) - f (d g) * _
  rw [he,he]

end bb

end
end SharpPeriods.SpecializationBaseChange
