module

public import PeriodAdmissibleBetti.Weight
public import PeriodFiniteHodge.Invariant

@[expose] public section

/-!
# Transport of rational weight quotients before choosing a polarization
-/

noncomputable section

namespace SharpPeriods.TateVariation

open Set Function Filter AlgebraicGeometry GeometricPeriods
open scoped Classical ComplexOrder Schemes Topology
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ}


open RelativeBetti.Monodromy (forms)
open RationalHodge (Agrees)
open AdmissibleBetti (Filtration Weights)
variable {W : Filtration P l} {c : Fin l → ℤ} (w : Weights W c)
  (i : Fin l) {s t u : Schemes.Point S}
variable (W)
abbrev high (x : Schemes.Point S) := W x i.succ
abbrev low (x : Schemes.Point S) := RationalHodge.low (W x i.castSucc) (high W i x)
abbrev V (x : Schemes.Point S) := RationalHodge.grade (W x i.castSucc) (high W i x)
abbrev Z (x : Schemes.Point S) := RationalHodge.graded (W x i.castSucc) (high W i x) (P.lattice.carrier x)
variable {W}

include w in
theorem full (x : Schemes.Point S) : Hodge.Full (Z W i x) :=
  RationalHodge.full_grade _ _ (w.increases x (Fin.castSucc_le_succ i)) (P.lattice.full x)
    ((RationalHodge.rational_iff _ _).mpr (w.defined x i.castSucc))
    ((RationalHodge.rational_iff _ _).mpr (w.defined x i.succ))

abbrev lift (γ : Path s t) : high W i s ≃ₗ[ℂ] high W i t :=
  RationalHodge.restrict (forms P γ) (w.transport γ i.succ)

def act (γ : Path s t) : V W i s ≃ₗ[ℂ] V W i t :=
  RationalHodge.map (forms P γ) (w.transport γ i.castSucc) (w.transport γ i.succ)

theorem action (γ : Path s t) (a : high W i s) :
    act w i γ ((low W i s).mkQ a)=(low W i t).mkQ (lift w i γ a) := rfl

theorem agrees (γ : Path s t) : Agrees (act w i γ) (Z W i s) (Z W i t) :=
  RationalHodge.maps _ _ _ (RationalHodge.lattice P γ 1 γ.target)

theorem join (γ : Path s t) (δ : Path t u) :
    act w i (γ.trans δ)=(act w i γ).trans (act w i δ) := by
  apply LinearEquiv.ext
  intro v
  obtain ⟨a,rfl⟩ := (low W i s).mkQ_surjective v
  rw [LinearEquiv.trans_apply,action,action,action]
  exact congrArg (low W i u).mkQ (Subtype.ext (DFunLike.congr_fun (FiniteHodge.join P γ δ) a.val))

theorem undo (γ : Path s t) (v : V W i s) : act w i γ.symm (act w i γ v)=v := by
  obtain ⟨a,rfl⟩ := (low W i s).mkQ_surjective v
  rw [action,action]
  exact congrArg (low W i s).mkQ (Subtype.ext (FiniteHodge.undo P γ a.val))


end SharpPeriods.TateVariation
