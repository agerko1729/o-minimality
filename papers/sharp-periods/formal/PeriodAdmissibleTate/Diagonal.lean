module

public import PeriodAdmissibleTate.Spaced

@[expose] public section

/-!
# The boundary monodromy condition for mixed Hodge–Tate structures
-/

noncomputable section

namespace SharpPeriods.AdmissibleTate

open Set Function RelativeBetti
open Hodge.Decomposition
open scoped ComplexOrder
set_option autoImplicit false

open AlgebraicGeometry GeometricPeriods AdmissibleBetti
open scoped Schemes

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {depth : Fin l → ℕ}
  {z : MixedComparison.Data P depth} {s : Schemes.Point S} {γ : Path s s}
  (w : RationalHodge.Weights z) (r : RationalHodge.RationalData z)
open CategoryTheory
open AdmissibleGraded (level)

def Diagonal (z : MixedComparison.Data P depth) :=
  ∀ x i j,j≠j.rev → (z.2.H x i).H j=⊥

theorem diagonal (d : ∀ i,depth i=0) : Diagonal z := by
  intro x i j h
  exact (h (Fin.ext (by have := j.isLt;have := d i;have := j.rev.isLt;omega))).elim

theorem typed (d : Diagonal z) (δ : Path s s) : Typed w δ := by
  intro i j
  by_cases h : j=j.rev
  · have p : (z.2.H s i).H j=⊤ := by
      apply top_unique
      rw [← (z.2.H s i).spans]
      apply iSup_le
      intro k
      by_cases e : k=k.rev
      · have t : k=j := by
          have a := congrArg Fin.val h
          have b := congrArg Fin.val e
          change j.val=depth i+1-(j.val+1) at a
          change k.val=depth i+1-(k.val+1) at b
          exact Fin.ext (by omega)
        rw [t]
      rw [d _ _ _ e]
      exact bot_le
    rw [p]
    exact fun _ _ => Submodule.mem_top
  rw [d _ _ _ h]
  rintro _ rfl
  exact map_zero _

variable {c : Fin l → ℤ}
include w r

theorem tate (d : Diagonal z) (a : StrictMono c) (b : ∀ i,c i%2=0)
    (q : Monodromy.Conclusion P γ) :
    C2 γ z.1.W c ∧ MQ γ z.1.W c=level (rational z.1.W s) c ∧
      MC γ z.1.W c=level (z.1.W s) c :=
  spaced w r q (typed w d γ) a.monotone (AdmissibleGraded.parity a 0 b)

theorem all (d : Diagonal z) (a : StrictMono c) (b : ∀ i,c i%2=0) {p : ℝ}
    (f : C(Monodromy.punctured p,Schemes.Point S)) (h : DiscMonodromy.Meromorphic f) :
    All f z.1.W c :=
  fun x γ => (tate w r d a b (DiscMonodromy.verified.localSystem S P p f h x γ)).1

theorem boundary (d : Diagonal z) (a : StrictMono c) (b : ∀ i,c i%2=0)
    {T : Schemes.Space} (i : S ⟶ T) (g : ℂ → Schemes.Point T) :
    AtGerm i g z.1.W c :=
  fun _ f h => all w r d a b f h.2.1


end SharpPeriods.AdmissibleTate
