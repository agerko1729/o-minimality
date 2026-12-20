module

public import PeriodTransverseSpecialization.Sections

@[expose] public section

/-!
# Tangential action on the supported sections
-/

namespace SharpPeriods.TransverseSpecialization

open Set Function SpecializationRelative SpecializationPiece

set_option autoImplicit false

noncomputable section

/-!
## Strict reduction of a supported filtered class to a constant jet
-/

section t9flags

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
  {F : FormalConnection.Flat R M} {g : R} (A : KM F g) (h : A.V 1 = ⊤)
variable [Algebra.Smooth ℂ R] [Module.Finite R M] (L : ℕ → Submodule R M)
  (hL : Antitone L) (hs : ∀ j,Saturated g (L j))

include A h hL hs in
theorem reduce {v w : Jet M} (hv : v ∈ flag L) (he : down R M v = target M g w) :
    reduced g v w ∈ flag L := by
  have _ := SpecializationAffine.reduced (R := R)
  let Q := fun j => L (j+1)
  have hw : w ∈ flag Q := by
    apply inverse_flag g Q (fun _ _ hj => hL (Nat.succ_le_succ hj)) (fun _ => hs _)
      (fun _ hr => annihilated A _ (SpecializationAffine.functions_uniform _) zero_lt_one (h.ge Submodule.mem_top) hr)
    rw [← he]
    intro j
    rw [down_at]
    exact (Q j).smul_mem _ (hv _)
  apply (flag L).sub_mem hv (flag_target g L hL ?_)
  intro j
  cases j with
  | zero => rw [starts];exact Submodule.zero_mem _
  | succ j => rw [next];exact (L (j+1)).smul_mem _ (hw j)

include hL hs in
theorem filtered : (L 0).map (sectionMap A h) =
    (induced A 1 (flag L)).comap (supported A).subtype := by
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    refine marked A 1 (v := Finsupp.single 0 v) (h.ge Submodule.mem_top) ?_
    intro j
    cases j with
    | zero => simpa using hv
    | succ j => simp
  intro v hv
  obtain ⟨w,hw,he,hv'⟩ := SpecializationPiece.lift A 1 hv
  have he' : project A h w = v.val := hv'
  obtain ⟨z,hz⟩ := represent A h (he'.symm ▸ v.prop)
  exact ⟨_,reduce A h L hL hs hw hz 0,Subtype.ext ((constant A h hz).trans he')⟩

end t9flags

/-!
## Tangential action on the supported sections
-/

section t9action

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
  {F : FormalConnection.Flat R M} {g : R} (A : KM F g) (h : A.V 1 = ⊤)
variable (d : Derivation ℂ R R) (hd : d g = 0)

def action : supported A →+ supported A :=
  (((connection A 1).apply d).comp (supported A).subtype.toAddMonoidHom).codRestrict
    (supported A).toAddSubgroup (fun y => by
      have he : g • y.val=0 := y.prop
      have hv := (connection A 1).leibniz d g y.val
      rw [he,map_zero,hd,zero_smul,zero_add] at hv
      exact hv.symm)

theorem action_section (v : M) : action A d hd (sectionMap A h v) = sectionMap A h (F.apply d v) := by
  apply Subtype.ext
  change project A h (along F g d (Finsupp.single 0 v)) = project A h (Finsupp.single 0 (F.apply d v))
  rw [along_single,hd,zero_smul,sub_zero]

variable [Algebra.Smooth ℂ R] [Module.Finite R M] [Module.Projective R M]
include h in
theorem action_unique (d' : Derivation ℂ R R) (h' : d' g = 0) (hr : ∀ r,g ∣ d r - d' r) :
    action A d hd = action A d' h' := by
  obtain ⟨c,hc⟩ := divisible g (d-d') hr
  refine AddMonoidHom.ext fun w => ?_
  obtain ⟨v,rfl⟩ := onto A h w
  rw [action_section,action_section,← sub_eq_zero,← map_sub (sectionMap A h) (F.apply d v) (F.apply d' v),kernel]
  refine ⟨F.apply c v,?_⟩
  simpa only [map_smul,map_sub,AddMonoidHom.smul_apply,AddMonoidHom.sub_apply] using
    DFunLike.congr_fun (congrArg F.apply hc.symm) v

end t9action

end
end SharpPeriods.TransverseSpecialization
