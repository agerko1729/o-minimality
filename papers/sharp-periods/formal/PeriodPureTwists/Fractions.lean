module

public import PeriodPureTwists.Vanishing
public import PeriodProj.Numerators

@[expose] public section

/-! # Weights of fractions on principal homogeneous opens. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureTwists
open Koszul Coherent

variable {ι : Type} (S : Face ι)
abbrev B (ι : Type) := Poly ι ℂ
abbrev q (ι : Type) := vars ι ℂ
abbrev D := Proj.Loc (q ι) S
abbrev U := Proj.chart ℂ (q ι) S
abbrev W (ι : Type) := twist ι ℂ (fun _ : Fin 1 => 0)
abbrev M (ι : Type) := Free ι ℂ 1
abbrev J := mon ℂ S.val
abbrev X := Proj.coord (q ι) S
abbrev a := Proj.incl (q ι) S

def scalar : M ι →ₗ[B ι] D S := (Algebra.linearMap (B ι) (D S)).comp (LinearMap.proj 0)

instance localized : IsLocalizedModule (Submonoid.powers (J S)) (scalar S) := by
  let f := Algebra.linearMap (B ι) (D S)
  refine IsLocalizedModule.Away.mk (IsLocalizedModule.Away.isUnit_algebraMap f (J S)) ?_ ?_
  · intro z
    obtain ⟨k,v,e⟩ := IsLocalizedModule.Away.surj f (J S) z
    exact ⟨k,fun _ => v,e⟩
  intro v w (h : f (v 0) = f (w 0))
  obtain ⟨k,e⟩ := IsLocalizedModule.Away.exists_of_eq (J S) h
  exact ⟨k,funext fun i => by rw [Subsingleton.elim i 0]; exact e⟩

def iso : Away.Loc (J S) (M ι) ≃ₗ[B ι] D S :=
  IsLocalizedModule.iso (Submonoid.powers (J S)) (scalar S)

theorem val_unit (v : M ι) : iso S (Away.unit _ _ v) = a S (v 0) := by
  change IsLocalizedModule.iso _ (scalar S) (LocalizedModule.mkLinearMap _ _ v) = scalar S v
  simp

def piece (c : ℤ) : Submodule ℂ (D S) :=
  ((W ι).localPiece c S.val).map (((iso S).restrictScalars ℂ).toLinearMap)

theorem fraction (k : ℕ) (m : M ι) :
    a S (J S)^k * iso S (Away.fraction _ _ k m) = a S (m 0) := by
  rw [←map_pow]
  change algebraMap (B ι) (D S) _ * _ = _
  rw [←Algebra.smul_def,←(iso S).map_smul,Away.clear,val_unit]

theorem mem (c : ℤ) (v : D S) : v∈piece S c ↔ ∃k,
    ∃x∈forms ι ℂ (weightAt c k S.val), a S (J S)^k * v = a S x := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨k,m,hm,rfl⟩ := ((W ι).mem_local c S.val).mp hy
    exact ⟨k,m 0,by simpa only [sub_zero] using (mem_twist _ _ _).mp hm 0,fraction S k m⟩
  rintro ⟨k,x,hx,e⟩
  let m : M ι := fun _ => x
  have hm : m∈(W ι).piece (weightAt c k S.val) :=
    (mem_twist _ _ _).mpr (fun _ => by simpa only [sub_zero])
  refine ⟨_,((W ι).mem_local _ _).mpr ⟨k,m,hm,rfl⟩,?_⟩
  exact (IsUnit.pow k (IsLocalization.Away.algebraMap_isUnit (S:=D S) (J S))).mul_left_cancel
    ((fraction S k m).trans e.symm)

end SharpPeriods.PureTwists
