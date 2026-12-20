module

public import PeriodHypercover.Truncated

@[expose] public section

/-!
# The common base map of an augmented diagram
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes


open Schemes

def zero (n : ℕ) : Arrow 0 n := ⟨Fin.elim0,fun i => i.elim0⟩

instance (n : ℕ) : Subsingleton (Arrow 0 n) :=
  ⟨fun _ _ => DFunLike.ext _ _ fun i => i.elim0⟩

variable {N : ℕ} {m n : ℕ}

namespace Truncated
variable (D : Truncated N)

def aug (hn : n ≤ N) : D.X n ⟶ D.X 0 := D.map (Nat.zero_le _) hn (zero n)

@[simp] theorem aug_zero (h : 0 ≤ N) : D.aug h = 𝟙 _ := by
  rw [aug,Subsingleton.elim (zero 0) OrderHom.id,D.id']

@[simp] theorem map_aug (hm : m ≤ N) (hn : n ≤ N) (f : Arrow m n) :
    D.map hm hn f ≫ D.aug hm = D.aug hn := by
  rw [aug,aug,← D.comp',Subsingleton.elim (f.comp (zero m)) (zero n)]

def toBase {S : Space} (p : D.X 0 ⟶ S) (hn : n ≤ N) : D.X n ⟶ S :=
  D.aug hn ≫ p

@[simp] theorem toBase_zero {S : Space} (p : D.X 0 ⟶ S) (h : 0 ≤ N) : D.toBase p h = p := by
  simp [toBase]

@[simp] theorem map_toBase {S : Space} (p : D.X 0 ⟶ S)
    (hm : m ≤ N) (hn : n ≤ N) (f : Arrow m n) :
    D.map hm hn f ≫ D.toBase p hm = D.toBase p hn := by
  rw [toBase,toBase,← Category.assoc,map_aug]

end Truncated

theorem Hom.aug {D E : Truncated N} (a : Hom D E) (hn : n ≤ N) :
    D.aug hn ≫ a.app 0 (Nat.zero_le _) = a.app n hn ≫ E.aug hn :=
  a.natural _ _ (zero n)

end SharpPeriods.Hypercover
