module

public import PeriodTateVariation.Flags
public import PeriodBettiModel.Flat

@[expose] public section

/-!
# A rational polarization varying flatly on the weight quotients
-/

noncomputable section

namespace SharpPeriods.TateVariation

open Set Function Filter AlgebraicGeometry GeometricPeriods
open scoped Classical ComplexOrder Schemes Topology
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ}


open AdmissibleBetti (Filtration Weights)
open HodgeWeights (Flag)
variable {W : Filtration P l} {c : Fin l → ℤ} (w : Weights W c) (h : Bounded w)
  (F : ℤ → Flag P) (a : ℕ → ℤ)
variable (p : Cuts W F a)

def polarization : (T W F a).Polarization (fun _ => 0) where
  first := w.first
  last := w.last
  H x i := hodge w i h x
  induced x i := induced w h F a p x i
  flat i x b hb d hd kb kd := by
    obtain ⟨U,hU,hu⟩ := hb
    obtain ⟨J,hJ,hj⟩ := hd
    filter_upwards [(RelativeBetti.contracts_scheme S).joins x (U∩J) (inter_mem hU hJ)] with y hy
    obtain ⟨γ,hγ⟩ := hy
    have r : RelativeBetti.Monodromy.forms P γ (b x)=b y :=
      (BettiModel.flat P.space _ P.stable U b).mp hu γ (fun t => (hγ t).1)
    have s : RelativeBetti.Monodromy.forms P γ (d x)=d y :=
      (BettiModel.flat P.space _ P.stable J d).mp hj γ (fun t => (hγ t).2)
    rw [← r,← s,cls w F a γ i _ kb,cls w F a γ i _ kd]
    exact hermitian w i γ h _ _

abbrev data : MixedComparison.Data P (fun _ : Fin l => 0) := ⟨_,polarization w h F a p⟩

theorem rational : RationalHodge.RationalData (data w h F a p) where
  rational := w.defined
  conjugation x i := by
    rw [← RationalHodge.fraction_eq]
    exact RationalHodge.fractions_fixed (full w i x)
  values x i := by
    rw [← RationalHodge.fraction_eq]
    exact (good w i h x).rational

def system : MixedFlags.System P l (weight a) where
  W := fun i x => W x i
  G := F
  n _ := 0
  a i := a i.val
  graded := polarization w h F a p
  rational := rational w h F a p
  increasing j e := by
    have t := p.increasing (show (⟨j,by omega⟩:Fin l)<⟨j+1,e⟩ by simp)
    exact mul_lt_mul_of_pos_left t (by decide)
  index i := by simp [weight]


end SharpPeriods.TateVariation
