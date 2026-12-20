module

public import PeriodSpecializationMonodromy.Weights

@[expose] public section

/-!
# Finite filtered pieces and positive degree shifts
-/

namespace SharpPeriods.SpecializationMonodromy

open Set Function SpecializationRelative SpecializationPiece SpecializationFlags

set_option autoImplicit false

noncomputable section

/-!
## Actions on the induced filtrations
-/

section momove

open scoped AlgebraicGeometry
open CategoryTheory AlgebraicGeometry AlgebraicBundle HodgeBundles GeometricPeriods
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {E : Image P}
    {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered E.F depth) (t : Hodge.Decomposition.Graded E.identify B)
    {U : Op S} {g : Op.ring U} (A : KM (E.F.affine U) g) (a : ℚ)
variable (i : Fin (l+1)) (p : ℤ)
theorem step_both : MapsTo (step (Op.sections U E.M) g a) (both B U i p) (both B U i (p-1)) := by
  intro v hv
  apply (both B U i (p-1)).sub_mem (raises B U i p (target_maps B U g i p hv))
  exact (both B U i (p-1)).smul_mem _ ⟨hv.1,falling B U (by omega) hv.2⟩

include t
theorem field_weight (d : Derivation ℂ (Op.ring U) (Op.ring U)) :
    MapsTo ((connection A a).apply d) (W B A a i) (W B A a i) := by
  apply tangent
  intro v hv
  obtain ⟨p,hp⟩ := exhaustive B t U v
  exact (griffiths B U g i p d ⟨hv,hp⟩).1

theorem residue_weight : RelativeMonodromy.Stable (N A a) (W B A a) := by
  intro i
  apply (SpecializationPiece.stable A a).into
  intro v hv
  obtain ⟨p,hp⟩ := exhaustive B t U v
  exact (step_both B (g := g) a i p ⟨hv,hp⟩).1

theorem weight_X : MapsTo (X A a) (W B A a i) (W B A (a+1) i) := by
  apply (SpecializationPiece.rising A a).into
  intro v hv
  obtain ⟨p,hp⟩ := exhaustive B t U v
  exact (target_maps B U g i p ⟨hv,hp⟩).1

theorem weight_D : MapsTo (D A a) (W B A (a+1) i) (W B A a i) := by
  apply (SpecializationPiece.falling A a).into
  intro v hv
  obtain ⟨p,hp⟩ := exhaustive B t U v
  exact (raises B U i p ⟨hv,hp⟩).1

theorem hodge_field (d : Derivation ℂ (Op.ring U) (Op.ring U)) :
    MapsTo ((connection A a).apply d) (H B A a p) (H B A a (p-1)) := by
  have ht := tangent A a d (griffiths B U g (Fin.last l) p d)
  rw [simultaneous B t,simultaneous B t,last B t,top_inf_eq,top_inf_eq] at ht
  exact ht

theorem hodge_X : MapsTo (X A a) (H B A a p) (H B A (a+1) p) := by
  have ht := (SpecializationPiece.rising A a).into (target_maps B U g (Fin.last l) p)
  rw [simultaneous B t,simultaneous B t,last B t,last B t,top_inf_eq,top_inf_eq] at ht
  exact ht

theorem hodge_D : MapsTo (D A a) (H B A (a+1) p) (H B A a (p-1)) := by
  have ht := (SpecializationPiece.falling A a).into (raises B U (Fin.last l) p)
  rw [simultaneous B t,simultaneous B t,last B t,last B t,top_inf_eq,top_inf_eq] at ht
  exact ht

theorem hodge_N : MapsTo (N A a) (H B A a p) (H B A a (p-1)) := by
  have ht := (SpecializationPiece.stable A a).into (step_both B (g := g) a (Fin.last l) p)
  rw [simultaneous B t,simultaneous B t,last B t,top_inf_eq,top_inf_eq] at ht
  exact ht

end momove

/-!
## Adjacent grades and the nilpotent part
-/

section moadj

variable {R L : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup L] [Module R L]
  {F : FormalConnection.Flat R L} {g : R} (A : KM F g) (a : ℚ)

theorem XN (w : Piece A a) : N A (a+1) (X A a w) = X A a (N A a w) := by
  have h := congrArg (X A a) (LinearMap.congr_fun (dx A a) w)
  have e := LinearMap.congr_fun (xd A a) (X A a w)
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,map_add,map_smul] at h e
  exact add_right_cancel (e.symm.trans h)

theorem DN (w : Piece A (a+1)) : N A a (D A a w) = D A a (N A (a+1) w) := by
  have h := congrArg (D A a) (LinearMap.congr_fun (xd A a) w)
  have e := LinearMap.congr_fun (dx A a) (D A a w)
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,map_add,map_smul] at h e
  exact add_right_cancel (e.symm.trans h)

end moadj

/-!
## Finite filtered pieces and positive degree shifts
-/

section mosep

open scoped AlgebraicGeometry
open CategoryTheory AlgebraicGeometry AlgebraicBundle HodgeBundles GeometricPeriods
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {E : Image P}
    {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered E.F depth) (t : Hodge.Decomposition.Graded E.identify B)
    {U : Op S} {g : Op.ring U} (A : KM (E.F.affine U) g) (a : ℚ)
include t
theorem positive (i : Fin (l+1)) (p : ℤ) (h : 0 < a) :
    BijOn (X A a) (↑(W B A a i ⊓ H B A a p)) (↑(W B A (a+1) i ⊓ H B A (a+1) p)) := by
  rw [← simultaneous B t,← simultaneous B t]
  refine ⟨(SpecializationPiece.rising A a).into (target_maps B U g i p),
    (adjacent A a (SpecializationSheaf.uniform A) h.ne').1.1.injOn,fun v hv => ?_⟩
  obtain ⟨w,hw,he,rfl⟩ := lift A (a+1) hv
  obtain ⟨u,⟨hu,ht⟩,hh⟩ := (divide B U g i p A h).2.2 (show w ∈ A.V (a+1) ⊓ both B U i p from ⟨he,hw⟩)
  exact ⟨mark A a u hu,marked A a hu ht,Subtype.ext (congrArg (above A (a+1)).mkQ hh)⟩

theorem full (v : Piece A a) : ∃ p,v ∈ H B A a p := by
  obtain ⟨w,hw,rfl⟩ := surjective A a v
  obtain ⟨p,hp⟩ := exhaustive B t U w
  exact ⟨p,marked A a hw hp⟩

theorem ends : ∃ p,H B A a p=⊥ := by
  obtain ⟨p,hp⟩ := SpecializationFlags.ends B t U
  exact ⟨p,by rw [H,hp,induced_bot]⟩

theorem finite (p : ℤ) : (H B A a p).FG := by
  let L := order B U p ⊓ A.V a
  let f : L →ₗ[Op.ring U] Piece A a :=
    ((above A a).mkQ.comp L.subtype).codRestrict _ (fun v => ⟨v.val,v.prop.2,rfl⟩)
  have h : f.range = H B A a p := by
    refine le_antisymm (fun _ ⟨v,he⟩ => he ▸ marked A a v.prop.2 v.prop.1) (fun _ hv => ?_)
    obtain ⟨w,hw,he,rfl⟩ := lift A a hv
    exact ⟨⟨w,hw,he⟩,rfl⟩
  have _ := Module.Finite.of_fg (SpecializationFlags.finite B t U p L inf_le_left)
  rw [← h,LinearMap.range_eq_map]
  exact Module.Finite.fg_top.map f

end mosep

end
end SharpPeriods.SpecializationMonodromy
