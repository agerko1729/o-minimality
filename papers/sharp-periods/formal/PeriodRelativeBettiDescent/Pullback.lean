module

public import PeriodRelativeBettiDescent.Insert

@[expose] public section

/-!
# Integral relative homology of the pullback over a contractible parameter space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Descent

open scoped BigOperators

open Set Topology CategoryTheory Cycles Geometric Strata

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace B]
  (u : X → Y) (g : B → Y) (b : B)

def fiber : Fiber u (g b) ≃ₜ level (pos u g) b where
  toFun z := ⟨⟨(b,z.1),z.2⟩,rfl⟩
  invFun z := ⟨z.1.1.2,z.1.2.trans (congrArg g z.2)⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Subtype.ext (Prod.ext z.2.symm rfl))
  continuous_toFun := ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.snd.comp continuous_subtype_val).subtype_mk _

variable (A : Set X)

def insertion : Transport.pair {z : Fiber u (g b) | z.1 ∈ A} ⟶ Transport.pair (locus u g A) :=
  Transport.ofMap ⟨fun x => ⟨(b,x.1),x.2⟩,(continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
    (fun _ h => h)

theorem preserved [ContractibleSpace B] (F : Covered u g A) (k : ℕ) :
    IsIso ((integral k).map (insertion u g b A)) :=
  insert_iso (fiber u g b) (fun _ => Iff.rfl) F _ (fun _ => rfl) k

structure Claims : Prop where
  pullback : ∀ (X Y B : Type) [TopologicalSpace X] [TopologicalSpace B] [ContractibleSpace B]
    (u : X → Y) (g : B → Y) (b : B) (A : Set X), Nonempty (Covered u g A) →
      ∀ k, IsIso ((integral k).map (insertion u g b A))

theorem verified : Claims where
  pullback _ _ _ _ _ _ u g b A h k := preserved u g b A h.some k

end SharpPeriods.RelativeBetti.Descent
