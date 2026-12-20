module

public import PeriodAlgebraicBundleAdic.Leaf

@[expose] public section

/-! # Principal localization on a union -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAdic
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleSaturated AlgebraicBundleUnion DeRham
open AlgebraicBundleCut.Open (base)
open scoped TensorProduct
variable (K L : Type) [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] (ι : Type)

variable {K ι} [Finite ι] [IsNoetherianRing K] [IsNoetherianRing L]
def Gives (I : Ideal (Poly K ι)) (J : Ideal (Poly L ι)) (h : I≤J.comap (lift K L ι).map) : Prop :=
  (complex K I).Test (complex L J) (arrow (lift K L ι) h) L
def Loc (I : Ideal (Poly K ι)) := Gives L I (ext L I) (extends_ L I)

theorem thick {I I' : Ideal (Poly K ι)} {J J' : Ideal (Poly L ι)}
    (p : I≤I') (q : J≤J') (t : I'≤I.radical) (u : J'≤J.radical)
    (i : I≤J.comap (lift K L ι).map) (j : I'≤J'.comap (lift K L ι).map) :
    Gives L I J i ↔ Gives L I' J' j := by
  have he := nested (lift K L ι) p q i j
  have hl := Formal.thick K p t
  have hr := Formal.thick L q u
  exact ⟨Data.forward he (along p) (along q) hl hr,Data.change he (along p) (along q) hl hr⟩

theorem radical (I : Ideal (Poly K ι)) : Loc L I ↔ Loc L I.radical :=
  thick L Ideal.le_radical (Ideal.map_mono Ideal.le_radical) le_rfl (Ideal.map_radical_le _) _ _

variable (a : K) [IsLocalization.Away a L]
include a in
theorem combine (I J : Ideal (Poly K ι)) (h : Loc L I) (k : Loc L J) (m : Loc L (I⊔J)) :
    Loc L (I⊓J) := by
  have : Module.Flat K L := IsLocalization.flat L (Submonoid.powers a)
  let X := ext L I ⊓ ext L J
  let Y := ext L (I⊔J)
  let b : ext L (I⊓J)≤X := Ideal.map_inf_le _
  let c : ext L I ≤ Y := Ideal.map_mono le_sup_left
  let d : ext L J ≤ Y := Ideal.map_mono le_sup_right
  have w : X≤(ext L (I⊓J)).radical := Ideal.le_radical.trans_eq (inter L I J).symm
  let f := lift K L ι
  let z : I⊓J ≤ X.comap f.map := Ideal.map_le_iff_le_comap.mp b
  apply (thick L le_rfl b Ideal.le_radical w (extends_ L (I⊓J)) z).mpr
  exact Data.cube (τ:=base L) (fun _ => rfl) (Formal.square K (I:=I) (I':=J) _ _ _ _)
    (Formal.square L inf_le_left inf_le_right c d)
    (nested f _ _ z (extends_ L I)) (nested f _ _ (extends_ L J) (extends_ L (I⊔J)))
    (nested f _ _ z (extends_ L J)) (nested f _ _ (extends_ L I) (extends_ L (I⊔J)))
    (along inf_le_left) (along le_sup_right) (along inf_le_right) (along le_sup_left)
    (along inf_le_left) (along d) (along inf_le_right) (along c)
    (linear f z) (linear f _) (linear f _) (linear f _)
    (Formal.mayer K _ _ _ _ rfl rfl) (Formal.mayer L _ _ _ _ rfl (Ideal.map_sup _ _ _)) h k m

include a in
theorem loc (I : Ideal (Poly K ι)) (h : Pieces K I) : Loc L I := by
  induction h with
  | leaf h => have := h; exact loc_leaf L _ a
  | same h _ ih => exact (radical L _).mpr (h.symm ▸ (radical L _).mp ih)
  | union _ _ _ i j k => exact combine L a _ _ i j k

end SharpPeriods.AlgebraicBundleAdic


end

/-! ## Generic finiteness, change of base and localization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleAdic

open AlgebraicBundleUnion
structure Claims : Prop where
  finite : ∀ {K ι : Type} [CommRing K] [Algebra ℂ K] [IsDomain K] [Algebra.Smooth ℂ K]
    [Finite ι] {n : ℕ} (_D : Coframe.Coordinates ℂ K (Fin n)) (I : Ideal (Poly K ι)),
    Pieces K I → (complex K I).FiniteAt
  change : ∀ {K L ι : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] (I : Ideal (Poly K ι)), Pieces K I → Pieces L (ext L I)
  open' : ∀ {K L ι : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] [Finite ι] [IsNoetherianRing K] [IsNoetherianRing L]
    (a : K) [IsLocalization.Away a L] (I : Ideal (Poly K ι)), Pieces K I → Loc L I
theorem verified : Claims where
  finite D I h := finite D I h
  change I h := pieces _ I h
  open' a _ I h := loc _ a I h

end SharpPeriods.AlgebraicBundleAdic
