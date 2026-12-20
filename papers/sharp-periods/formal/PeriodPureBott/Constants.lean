module

public import PeriodPureBott.Middle

@[expose] public section

/-! # Constants freely generate cohomology of the untwisted complex. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureBott
open Koszul
open PureEuler PureTwists PureBott.Diagram
variable {ι : Type} [LinearOrder ι] [Fintype ι] {S T U' : Face ι} (n : ℕ)
attribute [local instance] addV modV addY modY addZ modZ

omit [Fintype ι] [LinearOrder ι] in
theorem faithfulScalar (S : Face ι) : Injective (algebraMap ℂ (D S)) := by
  let f : B ι →ₐ[ℂ] ℂ := MvPolynomial.aeval (fun _ => 1)
  have e : IsUnit (f (J S)) := by
    change IsUnit (f (∏i∈S.val,MvPolynomial.X i))
    simp [f]
  let g : D S →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom (J S) e
  exact LeftInverse.injective (g:=g) g.commutes

def constant (S : Face ι) : V 0 S :=
  if S.val.card=1 then (read S 0).symm ⟨1,(chart S 1).mpr (U S).one_mem⟩ else 0

omit [Fintype ι] in
theorem value (S : Face ι) (b : ℂ) :
    (read S 0 (b • constant S)).val = if S.val.card=1 then algebraMap ℂ (D S) b else 0 := by
  unfold constant
  split
  · rw [(read S 0).map_smul,LinearEquiv.apply_symm_apply]
    exact Algebra.smul_def b (1:D S) |>.trans (mul_one _)
  rw [smul_zero,(read S 0).map_zero]
  rfl

omit [Fintype ι] in
theorem augment : (W ι).embed 0 constant = boundary _ (q ι) (Coherent.Pieces.slot (fun _ : Fin 1 => (1:B ι))) := by
  funext s
  rw [slot_at]
  by_cases e : s=∅
  · subst s
    simp [Coherent.Pieces.embed_zero]
  let t : Face ι := ⟨s,e⟩
  apply (iso t).injective
  have v := value t 1
  rw [one_smul,map_one,read_at] at v
  change iso t ((W ι).embed 0 _ t.val) = iso t (if t.val.card=1 then _ else _)
  rw [Coherent.Pieces.embed_at,v]
  split
  · rw [val_unit,map_one]
  rw [map_zero]

theorem scalar [Nonempty ι] : (twists (ι:=ι) 0).Generator 0 constant := by
  refine ⟨fun j h => ?_,?_,fun x hx => ?_,fun b y hy => ?_⟩
  · change j.val.card-1 ≠ 0 at h
    exact ite_eq_right (by omega)
  · change (W ι).cech 0 constant = 0
    apply (W ι).embed_inj 0
    rw [Coherent.Pieces.embed_boundary,augment,boundary_square,map_zero]
  · obtain ⟨y,b,e⟩ := scalar_zero x hx
    refine ⟨b,y,eq_add_of_sub_eq (funext fun j => ?_)⟩
    exact (read j 0).injective (Subtype.ext ((e j).trans (value j b).symm))
  let j : Face ι := ⟨{Classical.arbitrary ι},Finset.singleton_ne_empty _⟩
  have b0 : b • constant j = 0 := (congrFun hy j).trans
    ((twists 0).cartan.lower (fun _ h => by change _ < j.val.card-1 at h; simp [j] at h))
  have e := value j b
  rw [b0,(read j 0).map_zero,ite_eq_left (show j.val.card=1 from Finset.card_singleton _)] at e
  exact faithfulScalar j (e.symm.trans (map_zero _).symm)
end SharpPeriods.PureBott
