module

public import PeriodIsotrivialCurves.Tower

@[expose] public section

/-!
# Smooth locally trivial families and stability under arbitrary base change
-/

noncomputable section

namespace SharpPeriods.IsotrivialCurves

open Set Function CategoryTheory AlgebraicGeometry
open Schemes (Space Point along origin pull pr₁ pr₂ pullMap join fiber)
open IntrinsicFibers (Product condition Good start length System)
open GeometricPeriods (Pair)
open OrderedMarks (Splitting)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {X L S T Z : Space} {n : ℕ}

open ProjectiveMotion (ambient base target total)
variable {p : L ⟶ S} {Y U : Space}
variable (p)
def Fixed := ∃ (X : Space) (_ : PureIntrinsic.Projective X) (_ : IsIntegral X.left)
  (_ : SmoothOfRelativeDimension 1 X.hom), Nonempty (Product p X)

def Local := ∀ x : S.left, ∃ (T : Space) (f : T ⟶ S) (_ : QuasiCompact f.left) (_ : Smooth f.left),
  x∈range f.left ∧ Fixed (pr₂ p f)

variable {p}
theorem Fixed.local (d : Fixed p) : Local p := by
  obtain ⟨X,a,b,c,⟨D⟩⟩ := d
  intro x
  exact ⟨S,𝟙 S,inferInstance,inferInstance,⟨x,rfl⟩,X,a,b,c,⟨D.pull (𝟙 S)⟩⟩

theorem Local.pull (d : Local p) (g : U ⟶ S) : Local (pr₂ p g) := by
  intro x
  obtain ⟨T,f,_,_,⟨t,v⟩,X,a,b,c,⟨e⟩⟩ := d (g.left x)
  let h := pr₂ f g
  have : QuasiCompact h.left := inferInstanceAs (QuasiCompact (Limits.pullback.snd f.left g.left))
  have : Smooth h.left := inferInstanceAs (Smooth (Limits.pullback.snd f.left g.left))
  obtain ⟨y,_,u⟩ := Scheme.Pullback.exists_preimage_pullback t x v
  let A := (square p g).paste (square (pr₂ p g) h)
  exact ⟨_,h,inferInstance,inferInstance,⟨y,u⟩,X,a,b,c,⟨(square p f).reindex A (pr₁ f g) (condition f g) e⟩⟩

theorem Fixed.tower (f : T ⟶ S) (g : U ⟶ T) (d : Fixed (pr₂ p f)) : Fixed (pr₂ p (g ≫ f)) := by
  obtain ⟨X,a,b,c,⟨e⟩⟩ := d
  exact ⟨X,a,b,c,⟨(square p f).reindex (square p (g ≫ f)) g rfl e⟩⟩


end SharpPeriods.IsotrivialCurves
