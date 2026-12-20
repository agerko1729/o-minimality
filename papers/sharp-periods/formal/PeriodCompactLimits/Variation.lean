module

public import PeriodCompactLimits.Boundary
public import PeriodLogarithmicFlags.Width

@[expose] public section

/-!
# Griffiths transversality and regular comparison of the two filtrations
-/

noncomputable section

namespace SharpPeriods.CompactLimits

open Set Function Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods PureCup RegularSections
open Schemes (Space Point along)
open DeligneCech (points)
open Hodge (Vec)
open MixedComparison (V)
open AlgebraicBundle (Op)
open CompactRows (Motion High value Extends Move line Regular)
open HodgeWeights (Flag)
open BoundaryInvariance (Frame)
open Matrix
open scoped Classical Schemes Topology AffineRings
set_option autoImplicit false
variable {S X : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}
variable {d : ℤ} {D : PerversePeriods.Realization P d} {c : ℝ} (u : Frame D c)
  {ι : Type} [Fintype ι] (b : ι → Sect P) (B : Motion P X n)
  {e : ℕ} {he : 0<e} (Q : u.Chart he {0})



open DeligneStrata (Structure)
open DeligneSystems (Admissible Realized Identifies index)
variable (M : Structure P)

open DeligneStrata (W F Variation)

theorem parallel : Parallel (Endpoints B) := by
  apply BettiModel.parallel P.space P.degree P.stable (RelativeBetti.contracts_scheme S).joins
  intro x y γ v
  constructor
  · rintro ⟨p,k⟩
    exact ⟨p,(Move P γ).injective ((B.move γ p).trans k)⟩
  rintro ⟨p,rfl⟩
  exact ⟨p,(B.move γ p).symm⟩

theorem transverse {A W F G : Flag P} (s : HodgeFlags.Transverse D.image A W)
    (t : HodgeFlags.Transverse D.image F G) : HodgeFlags.Transverse D.image (A⊓F) (W⊓G) := by
  intro L n p z h k v a m w
  exact ⟨s L n p z h k v a (m.mono fun _ b => b.1) w,t L n p z h k v a (m.mono fun _ b => b.2) w⟩

namespace Model
variable {b B M} (a : Model b B M) (v : ∀ x,LinearIndependent ℂ fun i => b i x)
include a
omit [Fintype ι] in
theorem weight (t : ℤ) : Parallel (W M t) := by
  rcases lt_trichotomy t 0 with h|rfl|h
  · exact extreme (Or.inl (a.low h))
  · rw [show W M 0=Endpoints B from funext a.bottom];exact parallel B
  exact extreme (Or.inr (a.high h))

variable (D)
omit [Fintype ι] in
theorem flat_part (t : ℤ) : HodgeFlags.Step D.image (W M t) ∧ HodgeFlags.Transverse D.image (W M t) (W M t) := by
  have j : HodgeWeights.Rational (W M t) := fun x => (RationalHodge.rational_iff _ _).mp ((M x).rational t)
  obtain ⟨Y,h,k⟩ := (HodgeWeights.correspondence D _ j).mp (a.weight t)
  exact ⟨(HodgeFlags.criterion _ _).mpr ⟨Y,h⟩,HodgeFlags.transverse _ _ _ Y Y h h le_rfl (HodgeBundles.Preserves.stable _ k)⟩

include v
theorem filtered : HodgeFlags.Variation D (F M) where
  decreasing _ x := (M x).down (by omega)
  step p := by
    rcases lt_trichotomy p 1 with h|rfl|h
    · rw [a.down (by omega),←a.high (show 0<(1:ℤ) from one_pos)];exact (a.flat_part D 1).1
    · rw [a.hodge];exact RegularSections.subbundle D.image b (fun i => (a.regular i d D).1) v
    rw [a.up h,←a.low (show (-1:ℤ)<0 by decide)];exact (a.flat_part D (-1)).1
  transverse := LogarithmicFlags.transverse _ _ (fun p => by
    by_cases h : p≤0
    · exact Or.inl (congrFun (a.down h))
    exact Or.inr (congrFun (a.up (show 1<p+1 by omega))))

theorem joint_part (t p : ℤ) : HodgeFlags.Step D.image (W M t⊓F M p) ∧
    HodgeFlags.Transverse D.image (W M t⊓F M p) (W M t⊓F M (p-1)) := by
  have f := a.filtered D v
  have w := a.flat_part D t
  have g := f.transverse (p-1)
  rw [sub_add_cancel] at g
  refine ⟨?_,transverse w.2 g⟩
  rcases lt_trichotomy t 0 with k|rfl|k
  · rw [a.low k,bot_inf_eq,←a.low k];exact w.1
  · rcases lt_trichotomy p 1 with h|rfl|h
    · rw [a.down (by omega),inf_top_eq];exact w.1
    · rw [inf_comm,a.disjoint,←a.up (show 1<(2:ℤ) by decide)];exact f.step 2
    rw [a.up h,inf_bot_eq,←a.up h];exact f.step p
  rw [a.high k,top_inf_eq];exact f.step p

theorem variation (k : 1≤P.degree) : Variation M where
  effective := a.effective
  top x := congrFun (a.high (i:=P.degree) (by omega)) x
  joint _ R := a.joint_part R v
  accepted _ R _ w g := ⟨fun i x => (M x).up (g (Fin.castSucc_le_succ i)),fun i => a.weight (w i),a.filtered R v⟩
end Model

end SharpPeriods.CompactLimits
