module

public import PeriodRelativeBettiLocalSystem.Constant

@[expose] public section

/-!
# Complex and rational coordinates on the same Betti system
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LocalSystem

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set Filter
open scoped Classical Topology

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)
  {U W : Opens S} (hW : W ≤ U) (h : AllPoints F U) (ht : (F.rule k).System)

def coordinateC (x : S) (hx : x ∈ U) : Cohomology (F.tube U) k ≃ₗ[ℂ] F.V k x :=
  LinearEquiv.ofBijective _ (h x hx k)

def readAtC (s : flat F k W) (x : W) : Cohomology (F.tube U) k :=
  (coordinateC F k h x (hW x.2)).symm (s.val x.val)

theorem read_valueC (s : flat F k W) (x : W) :
    (F.restrictTo k U (readAtC F k hW h s x)).val x.val = s.val x.val :=
  (F.restrict_value k U (hW x.2) _).trans ((coordinateC F k h x (hW x.2)).apply_symm_apply (s.val x.val))

theorem field_inj (x : S) (hx : x ∈ U) (h : AllPoints F U) :
    Function.Injective (fun a => (F.restrictTo k U a).val x) := by
  intro a b e
  exact (h x hx k).1 ((F.restrict_value k U hx a).symm.trans (e.trans (F.restrict_value k U hx b)))

def readComplex (s : flat F k W) : LocallyConstant W (Cohomology (F.tube U) k) :=
  ⟨readAtC F k hW h s, coordinates_local F k (F.restrictTo k U) ht
    (fun x hx => field_inj F k x hx h) s _ (read_valueC F k hW h s) hW⟩

def showComplex (t : LocallyConstant W (Cohomology (F.tube U) k)) : flat F k W :=
  ⟨paste F k (F.restrictTo k U) t,paste_flat F k (F.restrictTo k U) hW t⟩

theorem show_valueC (t : LocallyConstant W (Cohomology (F.tube U) k)) (x : W) :
    (showComplex F k hW t).val x.val = (F.restrictTo k U (t x)).val x.val :=
  paste_value F k (F.restrictTo k U) t x.val x.2

def trivializeC : flat F k W ≃ₗ[ℂ] LocallyConstant W (Cohomology (F.tube U) k) where
  toFun := readComplex F k hW h ht
  invFun := showComplex F k hW
  left_inv s := (F.rule k).ext (fun x hx =>
    (show_valueC _ _ _ _ ⟨x,hx⟩).trans (read_valueC F k hW h s ⟨x,hx⟩))
  right_inv t := LocallyConstant.ext fun x => field_inj F k x (hW x.2) h
    ((read_valueC F k hW h _ x).trans (show_valueC F k hW t x))
  map_add' a b := LocallyConstant.ext fun x =>
    map_add (coordinateC F k h x (hW x.2)).symm (a.val x.val) (b.val x.val)
  map_smul' c a := LocallyConstant.ext fun x =>
    map_smul (coordinateC F k h x (hW x.2)).symm c (a.val x.val)

theorem trivializeC_res {V : Opens S} (hv : V ≤ W) (s : flat F k W) (x : V) :
    trivializeC F k (hv.trans hW) h ht ((F.rule k).res hv s) x =
      trivializeC F k hW h ht s ⟨x.val,hv x.2⟩ :=
  congrArg (coordinateC F k h x (hW (hv x.2))).symm ((F.rule k).res_eq hv s x.2)

theorem trivialize_compatible (s : sections F k W) (x : W) :
    Scalar.includeQ (F.tube U) k (trivialize F k hW h ht s x) = trivializeC F k hW h ht s.val x :=
  field_inj F k x (hW x.2) h ((read_value F k hW h s x).trans (read_valueC F k hW h s.val x).symm)

end SharpPeriods.RelativeBetti.LocalSystem
