module

public import PeriodPureGraded.Boundaries

@[expose] public section

/-! # The canonical edge comparison for a strict filtered complex -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureGraded
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration
variable {C : System} {P : Grade C} (F : Filtration P) (k : ℕ) (p : ℤ)

attribute [local instance] stepsAdd stepsModule

abbrev Page := (cocycles F k p) ⧸ boundaries F k p

def forget : cycles F k p →ₗ[ℂ] cocycles F k p :=
  (C.Z.subtype.comp (cycles F k p).subtype).codRestrict _ (fun x =>
    show Closed F k p x.val.val from ⟨x.prop.1,x.prop.2,by
      rw [show C.d x.val.val = 0 from x.val.prop];exact Submodule.zero_mem _⟩)

def edge : cycles F k p →ₗ[ℂ] Page F k p := (boundaries F k p).mkQ.comp (forget F k p)

theorem edge_zero (x) : edge F k p x = 0 ↔ Relation F p x.val.val := by
  change (boundaries F k p).mkQ _ = 0 ↔ _
  rw [←LinearMap.mem_ker,Submodule.ker_mkQ,boundary]
  rfl

theorem edge_onto (hs : F.Strict) : Surjective (edge F k p) := by
  intro z
  obtain ⟨x,rfl⟩ := (boundaries F k p).mkQ_surjective z
  have hx : Closed F k p x.val := x.prop
  obtain ⟨w,hw,he⟩ := lifts F hs k p x.val hx
  have g : w.val ∈ F.sub p := by
    rw [←sub_sub_self x.val w.val]
    exact (F.sub p).sub_mem hx.step (F.down (by omega) he)
  let y : cycles F k p := ⟨w,hw,g⟩
  have eq : x-forget F k p y ∈ boundaries F k p :=
    (boundary ..).mpr ⟨0,Submodule.zero_mem _,by rw [map_zero,sub_zero];exact he⟩
  refine ⟨y,Eq.symm (sub_eq_zero.mp ?_)⟩
  change (boundaries F k p).mkQ _ - (boundaries F k p).mkQ _ = 0
  rw [←map_sub,←LinearMap.mem_ker,Submodule.ker_mkQ]
  exact eq

variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℂ U] [Module ℂ V] [Module ℂ W] (f : U →ₗ[ℂ] V) (g : U →ₗ[ℂ] W)
  (hf : Surjective f) (hg : Surjective g) (h : f.ker = g.ker)

def identify : V ≃ₗ[ℂ] W :=
  (f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ h).trans (g.quotKerEquivOfSurjective hg))

theorem identify_eq (x) : identify f g hf hg h (f x) = g x := by
  change ((Submodule.quotEquivOfEq _ _ h).trans (g.quotKerEquivOfSurjective hg))
    ((f.quotKerEquivOfSurjective hf).symm ((f.quotKerEquivOfSurjective hf) (f.ker.mkQ x))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem same (hs : F.Strict) : (leading F k p).ker = (edge F k p).ker :=
  Submodule.ext fun x => (leading_zero F k p hs x).trans (edge_zero F k p x).symm

/-- The canonical first-page comparison under strictness. -/
def iso (hs : F.Strict) : Piece F k p ≃ₗ[ℂ] Page F k p :=
  identify _ _ (all_leading F k p) (edge_onto F k p hs) (same F k p hs)

theorem iso_eq (hs : F.Strict) (x) : iso F k p hs (leading F k p x) = edge F k p x :=
  identify_eq ..

end SharpPeriods.PureGraded
