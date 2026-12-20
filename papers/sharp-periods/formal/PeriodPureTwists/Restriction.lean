module

public import PeriodPureTwists.Product
public import PeriodProj.Restriction

@[expose] public section

/-! # Restriction in homogeneous coordinates and constants in the untwisted complex. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureTwists
open Koszul Coherent

variable {ι : Type} (S : Face ι)

def read (c : ℤ) : (W ι).localPiece c S.val ≃ₗ[ℂ] piece S c :=
  Submodule.equivMapOfInjective ((iso S).restrictScalars ℂ).toLinearMap (iso S).injective _

theorem read_at (c : ℤ) (x : (W ι).localPiece c S.val) : (read S c x).val = iso S x.val := rfl

variable [LinearOrder ι] {S} {T : Face ι} (h : S ≤ T)
abbrev widen := Proj.widen ℂ (q ι) h

theorem incl (v : B ι) : widen h (a S v) = a T v := Proj.change_incl ..

theorem smul (v : B ι) (x : D S) : widen h (v • x) = v • widen h x := by
  rw [Algebra.smul_def,Algebra.smul_def]
  change widen h (a S v * x) = a T v * widen h x
  rw [map_mul,incl]

theorem natural (x : Away.Loc (J S) (M ι)) :
    iso T (Away.restrict (M ι) (prod_sub (q ι) h) x) = widen h (iso S x) := by
  obtain ⟨k,v,rfl⟩ := Away.represent _ x
  have b : IsUnit (a T (J S)) := IsLocalization.Away.isUnit_of_dvd (J T) (prod_sub (q ι) h)
  apply (b.pow k).mul_left_cancel
  rw [←map_pow]
  change algebraMap (B ι) (D T) _ * _ = algebraMap (B ι) (D T) _ * _
  rw [←Algebra.smul_def,←Algebra.smul_def]
  rw [←smul,←(iso T).map_smul,←(iso S).map_smul,←(Away.restrict _ _).map_smul,
    Away.clear,Away.restrict_unit,val_unit,val_unit,incl]

theorem restrict (c : ℤ) (x : (W ι).localPiece c S.val) :
    (read T c ((W ι).res c h x)).val = widen h (read S c x).val := natural h _

theorem slot_at (z : M ι) (s : Finset ι) :
    boundary _ (q ι) (Pieces.slot (A:=ℂ) z) s = if s.card=1 then Away.unit _ _ z else 0 := by
  change (∑i∈s,sign s i • Away.restrict (M ι) (prod_sub (q ι) (Finset.erase_subset i s))
    (Pieces.slot (A:=ℂ) z (s.erase i))) = _
  have t (u : Finset ι) : Pieces.slot (A:=ℂ) z u = if u=∅ then Away.unit _ _ z else 0 := by
    unfold Pieces.slot
    by_cases e : u=∅
    · subst u
      simp
    simp [e]
  split
  · rename_i e
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp e
    rw [Finset.sum_singleton,t,ite_eq_left (Finset.erase_singleton i),Away.restrict_unit]
    simp [sign,Finset.filter_singleton]
  rename_i e
  apply Finset.sum_eq_zero
  intro i hi
  have v : s.erase i ≠ ∅ := fun f => e (by simpa [f] using (Finset.card_erase_add_one hi).symm)
  rw [t,ite_eq_right v,map_zero]
  exact zsmul_zero (sign s i)

theorem scalar_zero [Fintype ι] [Nonempty ι] (x : (W ι).OpenRow 0)
    (e : (W ι).cech 0 x = 0) : ∃y, ∃b : ℂ, ∀t,
      (read t 0 ((x - (W ι).cech 0 y) t)).val =
        if t.val.card = 1 then algebraMap ℂ (D t) b else 0 := by
  obtain ⟨y,z,hz,g⟩ := ordinary _ _ (fun _ => by simpa using Fintype.card_pos (α:=ι)) _ e
  have r : z 0 ∈ forms ι ℂ (↑(0:ℕ):ℤ) := (mem_twist _ _ _).mp hz 0
  rw [forms_nat] at r
  have c := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    (Nat.eq_zero_of_le_zero (MvPolynomial.IsHomogeneous.totalDegree_le r))
  refine ⟨y,(z 0).coeff 0,fun t => ?_⟩
  rw [read_at,←Pieces.embed_at,g,slot_at]
  split
  · rw [val_unit]
    exact (congrArg (a t) c).trans (IsScalarTower.algebraMap_apply ℂ (B ι) (D t) _).symm
  exact map_zero _

end SharpPeriods.PureTwists
