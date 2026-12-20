module

public import PeriodTransverseSpecialization.Filtered

@[expose] public section

/-!
# Ordinary base change realizes the principal quotient
-/

namespace SharpPeriods.TransverseSpecialization

open Set Function SpecializationRelative SpecializationPiece

set_option autoImplicit false

noncomputable section

/-!
## The supported grade represents the ordinary inverse image
-/

section t9quot

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
  {F : FormalConnection.Flat R M} {g : R} (A : KM F g) (h : A.V 1 = ⊤)
variable {L : Type} [AddCommGroup L] [Module R L] (q : M →ₗ[R] L)

/-- Sections of the inverse image on a principal closed subscheme. -/
structure Restricts (g : R) : Prop where
  onto : Surjective q
  kernel : ∀x,q x = 0 ↔ ∃ y,g • y=x

section
variable {N : Type} [AddCommGroup N] [Module R N] (p : M →ₗ[R] N)
  (hb : Surjective q) (ht : Surjective p) (hk : q.ker = p.ker)

def representer : L ≃ₗ[R] N :=
  ((q.quotKerEquivOfSurjective hb).symm.trans (Submodule.quotEquivOfEq _ _ hk)).trans
    (p.quotKerEquivOfSurjective ht)

omit [Algebra ℂ R] in
theorem represents (v : M) : representer q p hb ht hk (q v) = p v := by
  rw [representer,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    ← q.quotKerEquivOfSurjective_apply_mk hb v,LinearEquiv.symm_apply_apply,
    Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]
include hb ht hk in
omit [Algebra ℂ R] in
theorem exists_rep : ∃ e : L ≃ₗ[R] N, ∀v,e (q v)=p v :=
  ⟨representer q p hb ht hk,represents q p hb ht hk⟩
end

variable [Algebra.Smooth ℂ R] [Module.Finite R M] [Module.Projective R M] (b : Restricts q g)
include b in
theorem ker_eq : q.ker = (sectionMap A h).ker := by
  ext v
  exact (b.kernel v).trans (kernel A h v).symm

include b in
theorem comparison : ∃ e : L ≃ₗ[R] supported A,∀ v,e (q v) = sectionMap A h v :=
  exists_rep (N := supported A) q (sectionMap A h) b.onto (onto A h) (ker_eq A h q b)

def iso : L ≃ₗ[R] supported A := (comparison A h q b).choose
theorem on_section (v : M) : iso A h q b (q v) = sectionMap A h v :=
  (comparison A h q b).choose_spec v

theorem unique (e : L ≃ₗ[R] supported A) (he : ∀v,e (q v) = sectionMap A h v) : e = iso A h q b := by
  apply LinearEquiv.ext
  intro w
  obtain ⟨v,rfl⟩ := b.onto w
  rw [he,on_section]

theorem on_flag (P : ℕ → Submodule R M) (hP : Antitone P) (hs : ∀j,Saturated g (P j)) :
    ((P 0).map q).map (iso A h q b).toLinearMap =
      (induced A 1 (flag P)).comap (supported A).subtype := by
  have eq : (iso A h q b).toLinearMap.comp q = sectionMap A h :=
    LinearMap.ext (on_section A h q b)
  rw [← Submodule.map_comp,eq,filtered A h P hP hs]

theorem on_field (δ : L → L) (d : Derivation ℂ R R) (hd : d g=0)
    (he : ∀v,δ (q v)=q (F.apply d v)) (w : L) :
    iso A h q b (δ w) = action A d hd (iso A h q b w) := by
  obtain ⟨v,rfl⟩ := b.onto w
  rw [he,on_section,on_section,action_section]

end t9quot

/-!
## Ordinary base change realizes the principal quotient
-/

section t9tensor

open scoped TensorProduct
variable {R S M L : Type} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup L] [Module R L] [Module S L] [IsScalarTower R S L]

theorem tensor (g : R) (h : Surjective (algebraMap R S)) (he : RingHom.ker (algebraMap R S) = Ideal.span {g}) :
    Restricts (TensorProduct.mk R S M 1) g := by
  let j := TensorProduct.lid R M
  let u : R →ₗ[R] R := g • 1
  let v := Algebra.linearMap R S
  have hu (x : M) : u.rTensor M (j.symm x) = j.symm (g • x) := by
    apply j.injective
    simp only [j,TensorProduct.lid_symm_apply,LinearMap.rTensor_tmul,TensorProduct.lid_tmul,one_smul]
    simp [u]
  have hv (x : M) : v.rTensor M (j.symm x) = 1 ⊗ₜ[R] x := by
    rw [TensorProduct.lid_symm_apply,LinearMap.rTensor_tmul]
    exact congrArg (fun a : S => a ⊗ₜ[R] x) (map_one (algebraMap R S))
  have hh : Exact u v := by
    intro x
    change x ∈ RingHom.ker (algebraMap R S) ↔ ∃a,g*a=x
    rw [he,Ideal.mem_span_singleton]
    exact exists_congr fun _ => eq_comm
  constructor
  · intro z
    obtain ⟨y,hy⟩ := LinearMap.rTensor_surjective M (g := v) h z
    obtain ⟨x,rfl⟩ := j.symm.surjective y
    exact ⟨x,(hv x).symm.trans hy⟩
  intro x
  change 1 ⊗ₜ[R] x=0 ↔ _
  rw [← hv,rTensor_exact M hh h]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨a,rfl⟩ := j.symm.surjective y
    exact ⟨a,j.symm.injective ((hu a).symm.trans hy)⟩
  rintro ⟨w,rfl⟩
  exact ⟨_,hu w⟩

theorem base_change (g : R) (h : Surjective (algebraMap R S)) (he : RingHom.ker (algebraMap R S) = Ideal.span {g})
    {q : M →ₗ[R] L} (b : IsBaseChange S q) : Restricts q g := by
  have z := tensor (M := M) g h he
  have e (v : M) : b.equiv (TensorProduct.mk R S M 1 v) = q v := by
    rw [TensorProduct.mk_apply,IsBaseChange.equiv_tmul,one_smul]
  constructor
  · intro w
    obtain ⟨v,rfl⟩ := b.equiv.surjective w
    obtain ⟨a,rfl⟩ := z.onto v
    exact ⟨_,(e a).symm⟩
  exact fun v => by rw [← e,b.equiv.map_eq_zero_iff,z.kernel]

end t9tensor

end
end SharpPeriods.TransverseSpecialization
