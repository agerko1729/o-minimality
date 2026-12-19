module

public import PeriodPoint.Reduction

@[expose] public section

/-!
# Arithmetic and geometric branches on connected algebraic charts
-/

namespace SharpPeriods.Point

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## A generically regular equation for each geometric subquotient
-/

section Principal

open Descent AlgebraicChart Boxes Horizontal.Principal SharpPeriods.Lattice SharpLN.LN Matrix

variable {n a : ℕ} (A : Affine n a) (q : CPoly n)

abbrev away := A.cut (locus A q) (locus_open A q)

theorem away_test (hs : General.Semialgebraic A) : General.Semialgebraic (away A q) := by
  have he : Etale.base (away A q) 0 = Etale.good A q 0 := Set.ext fun _ => Affine.cut_part
  rw [General.Semialgebraic,he]
  exact Etale.good_test A q hs

theorem away_nonempty (hp : A.part.Nonempty) (hq : q ≠ 0) : (away A q).part.Nonempty := by
  obtain ⟨x,hx,he⟩ := witness hp (show OnOpen A (fun x => x ∈ locus A q) from ⟨q,hq,fun _ _ h => h⟩)
  exact ⟨x,Affine.cut_part.mpr ⟨hx,he⟩⟩

variable {A} (T : Component A) {M : Type} [AddCommGroup M] [Module T.K M] (B : Connection T.D M)
  {r : ℕ} (F : Descent.Basis T.K M r)

theorem principal : ∃ q : CPoly n, q ≠ 0 ∧ ∃ P : Equation (away A q) r,
    ∀ i j k, Represents T.pol (P.map i j k) (B.matrix F i j k) := by
  choose w hw ho using fun i => T.generic.generically_regular T.generates (B.matrix F i)
  obtain ⟨q,hq,h⟩ := OnOpen.all ho
  exact ⟨q,hq,⟨w,fun _ hx => h _ (Affine.cut_part.mp hx).1 (Affine.cut_part.mp hx).2⟩,hw⟩

theorem admissible_away {q : CPoly n} (P : Equation (away A q) r)
    (he : ∀ i j k, Represents T.pol (P.map i j k) (B.matrix F i j k))
    (hs : General.Semialgebraic A) (h : B.Arithmetic F) : General.Admissible (away A q) P.localMatrix := by
  let : Module (FunctionField n) M := Module.compHom M (algebraMap (FunctionField n) T.K)
  let : IsScalarTower (FunctionField n) T.K M := ⟨fun a b c => by
    change (a • b) • c = algebraMap (FunctionField n) T.K a • b • c
    rw [Algebra.smul_def,mul_smul]⟩
  let G := T.generic.cut (locus_open A q)
  let Z (i : Fin n) : Entries G (B.matrix F i) := ⟨P.map i,fun x hx => P.regular x hx i,he i⟩
  exact ⟨away_test A q hs,_,T.K,M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    T.D,G,T.frame,B,F,Z,T.generates,h,rfl⟩

theorem proper_equation (hs : General.Semialgebraic A) (h : Proper.Origin B) :
    ∃ (r : ℕ) (F : Descent.Basis T.K M r) (q : CPoly n) (P : Equation (away A q) r),
      q ≠ 0 ∧ (away A q).part.Nonempty ∧
        (∀ i j k, Represents T.pol (P.map i j k) (B.matrix F i j k)) ∧ General.Admissible (away A q) P.localMatrix := by
  obtain ⟨r,F,hf⟩ := h.frame T.frame T.extension_rule
  obtain ⟨q,hq,P,he⟩ := principal T B F
  exact ⟨r,F,q,P,hq,away_nonempty A q T.nonempty hq,he,admissible_away T B F P he hs hf⟩

end Principal

/-!
## Arithmetic and geometric branches on connected algebraic charts
-/

section Claims

open Descent AlgebraicChart Boxes Horizontal.Principal SharpPeriods.Lattice SharpLN.LN

structure Claims : Prop where
  connected : ∀ n a (A : Affine n a), IsConnected A.part → Nonempty (Component A)
  field : ∀ n a (A : Affine n a) (T : Component A),
    Module.Finite (FunctionField n) T.K ∧ T.generic.Generates ∧ T.ideal = vanishing A ∧
      ∃! D : Calculus T.K (Fin n), Extends D ordinary
  equation : ∀ n a r (A : Affine n a) (T : Component A) (P : Equation A r),
    General.Semialgebraic A → (P.Arithmetic T ∨ P.Projective T ∨ P.Reduces T) →
      General.Admissible A P.localMatrix ∧ GraphsOn A P.localMatrix 1
  principal : ∀ n a (A : Affine n a) (T : Component A) (M : Type) [AddCommGroup M] [Module T.K M]
    (B : Connection T.D M), General.Semialgebraic A → Proper.Origin B →
    ∃ (r : ℕ) (F : Descent.Basis T.K M r) (q : CPoly n) (P : Equation (away A q) r),
      q ≠ 0 ∧ (away A q).part.Nonempty ∧
        (∀ i j k, Represents T.pol (P.map i j k) (B.matrix F i j k)) ∧ General.Admissible (away A q) P.localMatrix

theorem verified : Claims where
  connected _ _ A h := ⟨connected A h⟩
  field _ _ _ T := ⟨T.finite,T.generates,T.ideal_eq,T.D,T.extension_rule,fun _ h => T.unique h⟩
  equation _ _ _ A T P hs h := by
    have ht : General.Admissible A P.localMatrix := by
      rcases h with h | h | h
      · exact P.of_arithmetic T hs h
      · exact P.of_projective T hs h
      · exact P.admissible T hs h
    exact ⟨ht,ht.unrestricted⟩
  principal _ _ _ T _ _ _ B := proper_equation T B

end Claims

end
end SharpPeriods.Point
