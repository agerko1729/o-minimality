module

public import PeriodTransverseSpecialization.FiberFlags

@[expose] public section

/-!
# The canonical geometric comparison over a smooth Cartier divisor
-/

namespace SharpPeriods.TransverseSpecialization

open Set Function SpecializationRelative SpecializationPiece

set_option autoImplicit false

noncomputable section

/-!
## Saito's weight shift on the nearby sections of a smooth divisor
-/

section t9res

open RelativeMonodromy
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  (J : Module.End R M) (hz : J=0)
include hz

theorem centered_zero (k : ℤ) : centered J k = if 0 ≤ k then ⊤ else ⊥ := by
  have he : J^1=0 := by rw [pow_one,hz]
  split
  · exact top_unique ((high J he).ge.trans (increasing J (by omega)))
  exact bot_unique ((increasing J (by omega)).trans (low J he).le)

variable {l : ℕ} (W : Fin (l+1) → Submodule R M) (c : Fin l → ℤ) (k : ℤ)

theorem relative_zero : relative J W c k = ⨆ (i : Fin l) (_ : c i ≤ k), W i.succ := by
  unfold relative
  refine iSup_congr fun i => ?_
  rw [centered_zero J hz]
  by_cases e : c i ≤ k <;> simp [e]

theorem cutoff (h : Monotone W) (h₀ : W 0=⊥)
    (j : Fin (l+1)) (hj : ∀i,c i ≤ k ↔ i.succ ≤ j) : relative J W c k = W j := by
  rw [relative_zero J hz]
  refine le_antisymm (iSup_le fun i => iSup_le fun he => h ((hj i).mp he)) ?_
  cases j using Fin.cases with
  | zero => rw [h₀]; exact bot_le
  | succ i => exact le_iSup₂_of_le i ((hj i).mpr le_rfl) le_rfl

end t9res

/-!
## All Hodge and weight levels on the supported nearby grade
-/

section t9Hodge

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
  (f : X ⟶ Y) (U : Op X) (V : Op Y) (h : U.val ≤ f.left ⁻¹ᵁ V.val)
open HodgeComparison HodgeBundles GeometricPeriods
variable {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f)
  (D : Image P) (E : Image Q) {k : AlgebraicBundleInverse.Inverse f D.M ≅ E.M}
  (hk : AlgebraicBundleInverse.Agrees f C D E k)
variable {g : Op.ring V} (T : Divisor (ring f U V h) g) (A : KM (D.F.affine V) g)
open SpecializationMonodromy
variable {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth)

def Flags (e : Op.sections U E.M → supported A) :=
  (∀ i w, (e w).val∈W B A 1 i ↔ Tests f U C D E (B.W i) w) ∧
  (∀ p w, (e w).val∈H B A 1 p ↔ Tests f U C D E (B.G (p+1)) w) ∧
  (∀ (c : Fin l → ℤ) (r : ℤ),
    SpecializationMonodromy.M B A 1 c r = ⨆ (i : Fin l) (_ : c i≤r), W B A 1 i.succ)

def Horizontal (e : letI := moduleAt (M := E.M) f U V h
    Op.sections U E.M ≃ₗ[Op.ring V] supported A) :=
  letI := moduleAt (M := E.M) f U V h
  letI := SpecializationSheaf.finite D.M V
  Restriction (q := sections f U V h k) T (D.F.affine V) A (E.F.affine U) e

include hk in
theorem Hodge (e : letI := moduleAt (M := E.M) f U V h
    Op.sections U E.M ≃ₗ[Op.ring V] supported A)
    (he : Horizontal (k := k) f U V h D E T A e) : Flags f U V C D E A B e := by
  let _ := moduleAt (M := E.M) f U V h
  have _ := SpecializationSheaf.finite D.M V
  have aux (P' : ℕ → Part D.M) (hP : Antitone (fun j => (P' j).sections V)) (w : Op.sections U E.M) :
      (e w).val∈induced A 1 (flag (fun j => (P' j).sections V)) ↔ Tests f U C D E (P' 0) w := by
    change e w ∈ (induced A 1 _).comap (supported A).subtype ↔ _
    rw [←he.2.2 _ hP (fun j => SpecializationSheaf.saturated _ V g),Submodule.mem_map_equiv,
      LinearEquiv.symm_apply_apply]
    exact fibers f U V h C D E hk T.onto _ w
  refine ⟨fun i w => aux (fun _ => B.W i) (fun _ _ _ => le_rfl) w,fun p w => ?_,?_⟩
  · have hh := aux (fun j => B.G (p+j+1)) (SpecializationFlags.diagonal B V p) w
    simpa only [Nat.cast_zero,add_zero,H,SpecializationFlags.order] using hh
  exact fun c r => relative_zero (N A 1) (no_residue A (top A T.transverse)) _ _ _

end t9Hodge

/-!
## The canonical geometric comparison over a smooth Cartier divisor
-/

section t9geometric

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
  (f : X ⟶ Y) (U : Op X) (V : Op Y) (h : U.val ≤ f.left ⁻¹ᵁ V.val)
open HodgeComparison HodgeBundles GeometricPeriods
variable {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f)
  (D : Image P) (E : Image Q) {k : AlgebraicBundleInverse.Inverse f D.M ≅ E.M}
  (hk : AlgebraicBundleInverse.Agrees f C D E k)
variable {g : Op.ring V} (T : Divisor (ring f U V h) g) (A : KM (D.F.affine V) g)

def Window :=
  letI := moduleAt (M := E.M) f U V h
  letI := SpecializationSheaf.finite D.M V
  A.V 1 = ⊤ ∧ N A 1 = 0 ∧ (∀a : ℚ,a<1 → Subsingleton (Piece A a)) ∧
  ∃! e : Op.sections U E.M ≃ₗ[Op.ring V] supported A,
    Horizontal (k := k) f U V h D E T A e ∧
      ∀ {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth),Flags f U V C D E A B e

include hk in
theorem window (hb : AlgebraicBundleInverse.Parallel f E.F D.F k) :
    Window (k := k) f U V h C D E T A := by
  let _ := moduleAt (M := E.M) f U V h
  have _ := SpecializationSheaf.finite D.M V
  have _ := SpecializationSheaf.projective D.M V
  have ht := top A T.transverse
  refine ⟨ht,no_residue A ht,fun _ ha => early_vanish A ht ha,?_⟩
  obtain ⟨e,he,he'⟩ := compare T _ (restricts f U V h _ (matching f C D E hk) T) A (all_pulls f U V h hb)
  exact ⟨e,⟨he,fun B => Hodge f U V h C D E hk T A B e he⟩,fun _ hj => he' _ hj.1⟩

def Geometric :=
  ∃! u : AlgebraicBundleInverse.Inverse f D.M ≅ E.M,
    (AlgebraicBundleInverse.Agrees f C D E u ∧ AlgebraicBundleInverse.Parallel f E.F D.F u) ∧
    ∀ (U : Op X) (V : Op Y) (h : U.val ≤ f.left ⁻¹ᵁ V.val)
      (g : Op.ring V) (T : Divisor (ring f U V h) g) (A : KM (D.F.affine V) g),
      Window (k := u) f U V h C D E T A

theorem geometric (hE : Rational E.F) (hD : RegularSingular D.F) : Geometric f C D E := by
  obtain ⟨k,hk,hu⟩ := AlgebraicBundleInverse.geometric f C D E hE hD
  exact ⟨k,⟨hk,fun U V h _ T A => window f U V h C D E hk.1 T A hk.2⟩,fun _ hu' => hu _ hu'.1⟩

theorem global (a b : ℤ) : Geometric f C (GeometricGlobal.image P a) (GeometricGlobal.image Q b) :=
  geometric f C _ _ (GeometricGlobal.rational Q b) (GeometricGlobal.regular P a)

end t9geometric

end
end SharpPeriods.TransverseSpecialization
