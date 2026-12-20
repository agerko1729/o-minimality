module

public import PeriodKashiwaraPrimitive.Independent

@[expose] public section

/-!
# Primitive cohomology of the monodromy grade on an original weight interval
-/

noncomputable section

namespace SharpPeriods.KashiwaraPrimitive

open Function Set Module
open MixedSubobjects (System Maps ofMixed)
open DeligneGeometry (Mixed)
open scoped Classical ComplexOrder
set_option autoImplicit false
variable {V : Type} [AddCommGroup V] [Module ℂ V] (H : System V) (A B : Submodule ℂ V)
  (c : ℤ) (N : End ℂ V) (j : ℕ)


def layer (m : ℤ) := B⊓H.M m
def below (m : ℤ) := layer H B m⊓(A⊔H.M (m-1))
def primitive := layer H B (c+j)⊓(A⊔H.M (c-j-3)).comap (N^(j+1))
def hodge (p : ℤ) := types H (primitive H A B c N j) (below H A B (c+j)) (c+j) p

structure Data : Prop where
  finite : H.X.Finite
  low : H.Sub A
  high : H.Sub B
  includes : A≤B
  stable : MapsTo N A A
  stable' : MapsTo N B B
  log : Maps H H N 1

namespace Data
variable {H A B N} (t : Data H A B N)
include t

theorem power (k : ℕ) : Maps H H (N^k) k := by
  refine ⟨fun i _ a => KashiwaraGlue.move_power (t.log.weight) k a,?_⟩
  intro s p
  have q : KashiwaraLimit.Shift N (H.F s) 1 := t.log.2 s
  simpa using q.pow k p

theorem primitive_sub : H.Sub (primitive H A B c N j) :=
  (t.high.inf (H.weight_sub _)).inf ((t.power _).comap (t.low.sup (H.weight_sub _)))

theorem below_sub (m : ℤ) : H.Sub (below H A B m) :=
  (t.high.inf (H.weight_sub _)).inf (t.low.sup (H.weight_sub _))

theorem contains : below H A B (c+j)≤primitive H A B c N j := by
  rintro x ⟨u,v⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp v
  refine ⟨u,?_⟩
  change (N^(j+1)) (a+b)∈A⊔H.M (c-j-3)
  rw [map_add,show c-j-3=c+j-1-2*↑(j+1) by omega]
  exact Submodule.add_mem_sup (KashiwaraGlue.stable_power t.stable _ ha) ((t.power _).weight _ hb)

theorem span_types : (⨆ p,hodge H A B c N j p)=primitive H A B c N j :=
  span (t.contains c j) (t.primitive_sub c j) (inf_le_left.trans inf_le_right)
    (fun _ u => ⟨u.1.1,Submodule.mem_sup_right u.2⟩) t.finite

theorem independent_types (p : ℤ) :
    hodge H A B c N j p⊓(⨆ q : {q : ℤ // q≠p},hodge H A B c N j q)≤below H A B (c+j) :=
  independent (t.contains c j) (t.primitive_sub c j) (t.below_sub _) (inf_le_left.trans inf_le_right)
    (fun _ u => ⟨u.1.1,Submodule.mem_sup_right u.2⟩) p
end Data


end SharpPeriods.KashiwaraPrimitive
