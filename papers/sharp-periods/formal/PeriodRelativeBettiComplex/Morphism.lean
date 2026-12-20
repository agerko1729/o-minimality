module

public import PeriodRelativeBettiComplex.Filter

@[expose] public section

/-!
# Maps of bicomplexes and their augmentations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

namespace Rows

structure Hom (R S : Rows) where
  atRow : ∀ i, Map (R.row i) (S.row i)
  law : ∀ i x, S.step i (atRow (i+1) x) = atRow i (R.step i x)

namespace Hom

variable {R S T : Rows} (f : Hom R S)

def map : Map R.total S.total where
  toLinear := LinearMap.pi fun i => (f.atRow i).toLinear.comp (LinearMap.proj i)
  graded h i := (f.atRow i).graded (h i)
  commutes z := by
    funext i
    change S.step i (f.atRow (i+1) _) + sign i • (S.row i).d (f.atRow i _) =
      f.atRow i (R.step i (z (i+1)) + sign i • (R.row i).d (z i))
    rw [f.law,Map.commutes,Map.add,Map.smul]
    rfl

theorem apply (x : R.V) (i : ℕ) : f.map x i = f.atRow i (x i) := rfl

theorem short {n} {x : R.V} (h : R.short n x) : S.short n (f.map x) :=
  fun i hi => by rw [apply,h i hi,Map.zero]

def tail : Hom R.tail S.tail := ⟨fun i => f.atRow (i+1),fun i => f.law (i+1)⟩

theorem commutes : S.augment.comp f.tail.map = (f.atRow 0).comp R.augment :=
  Map.ext fun x => f.law 0 (x 0)

def comp (g : Hom S T) (f : Hom R S) : Hom R T where
  atRow i := (g.atRow i).comp (f.atRow i)
  law i x := (g.law i _).trans (congrArg (g.atRow i) (f.law i x))

theorem map_comp (g : Hom S T) : (g.comp f).map = g.map.comp f.map := Map.ext fun _ => rfl

end Hom

end Rows

end SharpPeriods.Hyperdescent
