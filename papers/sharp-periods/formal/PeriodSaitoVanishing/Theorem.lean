module

public import PeriodSaitoVanishing.Compatibility

@[expose] public section

/-!
# Intrinsic weights for the open and intermediate curve extensions
-/

noncomputable section

namespace SharpPeriods.SaitoVanishing

open Set Function Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryV BoundaryMinimal
open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryCyclic (meet)
set_option autoImplicit false

open KashiwaraGlue (Flag Bounded Relative Data glue Support)
open SaitoDifferential (Localizes Extends Between moduleStep)
variable {r : ℕ} {A : Sq K r} (h : Specializable A)
  (W : Flag K (Row K r)) (M : Flag ℂ (Gr A (0+1)))
local notation "d" => backward h 0
local notation "q" => forward h 0
local notation "B" => N h (0+1)


structure Result : Prop where
  bounded : Bounded (direct h W M)
  unique : ∀ L,Filtered h W M L ↔ L=direct h W M
  strictSupport : ∀ L,Minimal h W M L ↔ L=intermediate h W M
  directGrade : ∀ k,Extends (W (k-1)) (weights h W M k) (direct h W M k)
  imageGrade : ∀ k,Extends (W (k-1)) (weights h W M k⊓(d).range) (intermediate h W M k)
  adjacent : ∀ k,(grade A 0 (direct h W M k)).map q=KashiwaraGlue.openStar B (nearby W) M k
  positive : ∀ k b,0<b → grade A b (direct h W M k)=induced A b (W (k-1)) ∧
    grade A b (intermediate h W M k)=induced A b (W (k-1))

variable {h W M}
theorem Input.result (p : Input h W M) : Result h W M := by
  refine ⟨p.finite,p.canonical,p.image_unique,p.extension,p.middle_spec,fun k => ?_,fun k b t => ?_⟩
  · rw [(p.extension k).2.2,map_weights]
  exact ⟨SaitoDifferential.plus_grade h (p.flat _) (p.extension k).1 (p.extension k).2.1 t,
    SaitoDifferential.plus_grade h (p.flat _) (p.middle_spec k).1 (p.middle_spec k).2.1 t⟩

open KashiwaraWeights (Chain steps)
open BoundaryFiltered (Cut)
structure Claims : Prop where
  intrinsic : ∀ {r : ℕ} {A : Sq K r} {h : Specializable A} {W : Flag K (Row K r)}
    {M : Flag ℂ (Gr A (0+1))},Input h W M → Result h W M
  exact : ∀ {r : ℕ} {A : Sq K r} (_ : Specializable A) {l : ℕ} {c : Fin l → ℤ}
    {U : Fin (l+1) → Submodule K (Row K r)} {F : ℤ → Submodule K (Row K r)}
    (g : BoundaryFiltered.Hodge A F) (P : Submodule O (Row K r)),Cut A P → BoundaryFlag.Flags F U →
    Chain U c → (∀ i,MapsTo (operator A) (U i) (U i)) →
    ∀ L : Flag O (Row K r),(∀ k,Stable A (L k) ∧ Localizes (L k) (steps U c (k-1))) →
      (BoundaryPull.Covered A F U ↔ Compatible g P L) ∧ (Compatible g P L → Joint g P L)

theorem verified : Claims where
  intrinsic := @Input.result
  exact h _ _ _ _ g P z a w p L t := by
    have u := detect h g P z a w p L t
    exact ⟨u,fun v => (strict h g P z a w p L t (u.mpr v)).2⟩


end SharpPeriods.SaitoVanishing
