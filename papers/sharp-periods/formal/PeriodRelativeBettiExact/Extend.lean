module

public import PeriodRelativeBettiExact.Snake
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

@[expose] public section

/-!
# Extending a nonnegative cochain sequence by zero preserves the connecting map
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

namespace Snake

variable {C : Type*} [Category C] [Abelian C]
  {A : ShortComplex (CochainComplex C ℕ)} (h : A.ShortExact)
local notation "e" => embeddingUpNat

abbrev extended (A : ShortComplex (CochainComplex C ℕ)) := A.map (embeddingUpNat.extendFunctor C)

include h in
theorem plus : (extended A).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  cases n with
  | ofNat k =>
    exact ShortComplex.shortExact_of_iso (A.mapNatIso (embeddingUpNat.extendFunctorCompEvalIso C (i := k) rfl)).symm
      ((shortExact_iff_degreewise_shortExact _).mp h k)
  | negSucc k =>
    have hh (B : CochainComplex C ℕ) : IsZero ((B.extend e).X (Int.negSucc k)) :=
      B.isZero_extend_X _ _ fun j => by change (j : ℤ) ≠ Int.negSucc k;omega
    exact { exact := ShortComplex.exact_of_isZero_X₂ _ (hh A.X₂), mono_f := (hh A.X₁).mono _, epi_g := (hh A.X₃).epi _ }

abbrev ev (B : CochainComplex C ℕ) (i : ℕ) := B.extendXIso e (i := i) (i' := (i:ℤ)) rfl
abbrev cv (B : CochainComplex C ℕ) (i : ℕ) := B.extendCyclesIso e (j := i) (j' := (i:ℤ)) rfl
abbrev hv (B : CochainComplex C ℕ) (i : ℕ) := B.extendHomologyIso e (j := i) (j' := (i:ℤ)) rfl

theorem component {B L : CochainComplex C ℕ} (f : B ⟶ L) (i : ℕ) :
    (ev B i).inv ≫ (extendMap f e).f i = f.f i ≫ (ev L i).inv := by
  rw [extendMap_f f e (i := i) (i' := (i:ℤ)) rfl,Iso.inv_hom_id_assoc]

theorem differential (B : CochainComplex C ℕ) (i j : ℕ) :
    (ev B i).inv ≫ (B.extend e).d i j = B.d i j ≫ (ev B j).inv := by
  rw [B.extend_d_eq e (i := i) (j := j) (i' := (i:ℤ)) (j' := (j:ℤ)) rfl rfl,Iso.inv_hom_id_assoc]

theorem cycles (B : CochainComplex C ℕ) (i : ℕ) :
    (cv B i).inv ≫ (B.extend e).iCycles i = B.iCycles i ≫ (ev B i).inv :=
  B.extendCyclesIso_inv_iCycles e rfl

theorem classes (B : CochainComplex C ℕ) (i : ℕ) :
    (cv B i).inv ≫ (B.extend e).homologyπ i = B.homologyπ i ≫ (hv B i).inv :=
  (B.homologyπ_extendHomologyIso_inv e rfl).symm

theorem via_plus (i j : ℕ) (hij : (up ℕ).Rel i j) (h' : (up ℤ).Rel i j) :
    (hv A.X₃ i).inv ≫ (plus h).δ i j h' = h.δ i j hij ≫ (hv A.X₁ j).inv := by
  obtain ⟨Z,z,a,y,hz,ha,hy⟩ := testing h i j
  have eq := rule h hij z a y ha hy
  let z' := z ≫ (cv A.X₃ i).inv
  let y' := y ≫ (cv A.X₁ j).inv
  let a' := a ≫ (ev A.X₂ i).inv
  have ha' : a' ≫ (extendMap A.g e).f i = z' ≫ (A.X₃.extend e).iCycles i := by
    simp only [a',z',Category.assoc,component,cycles,← reassoc_of% ha]
  have hy' : y' ≫ (A.X₁.extend e).iCycles j ≫ (extendMap A.f e).f j = a' ≫ (A.X₂.extend e).d i j := by
    simp only [a',y',Category.assoc,reassoc_of% cycles,component,differential,reassoc_of% hy]
  have he : z' ≫ (A.X₃.extend e).homologyπ i ≫ (plus h).δ i j h' =
      y' ≫ (A.X₁.extend e).homologyπ j := rule (plus h) h' z' a' y' ha' hy'
  simp only [z',y',Category.assoc,classes] at he
  erw [reassoc_of% classes A.X₃ i] at he
  let _ := hz
  apply (cancel_epi (A.X₃.homologyπ i)).mp
  apply (cancel_epi z).mp
  erw [he,reassoc_of% eq]
  rfl

end Snake

end SharpPeriods.RelativeBetti.LongExact
