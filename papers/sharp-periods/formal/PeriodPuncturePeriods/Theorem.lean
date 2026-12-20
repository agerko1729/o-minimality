module

public import PeriodPuncturePeriods.Primitive
public import PeriodPuncturePeriods.Values

@[expose] public section

/-!
# Complete detection of periods by winding about the poles
-/

noncomputable section

namespace SharpPeriods.PuncturePeriods

open Set Function unitInterval PathCocycles MarkedLine
open scoped Topology
set_option autoImplicit false

variable {n : ℕ} {a : Fin n → ℂ} {G : Type} [AddCommGroup G]


structure Claims : Prop where
  circles : ∀ {n : ℕ} (a : Fin n → ℂ),Injective a →
    PathConnectedSpace (Line a) ∧ ∀ i {e},0<e → ∃ s : Radius a i,s.r<e
  criterion : ∀ {n : ℕ} {a : Fin n → ℂ} {G : Type} [AddCommGroup G]
    {u : Arc (Line a) → G},Closed u → Injective a → ∀ s : ∀ i,Radius a i,
    (∀ i,u (s i).loop=0) ↔ ∃ v,Primitive u v
  winding : ∀ {n : ℕ} {a : Fin n → ℂ} {i : Fin n} (s : Radius a i) (j : Fin n),
    dlog (pole a j) s.loop=if j=i then turn else 0

theorem verified : Claims where
  circles a h := ⟨connected a,radius a h⟩
  criterion h a s := ⟨primitive h a s,fun ⟨_,e⟩ i => by rw [e,(s i).returns,sub_self]⟩
  winding := fun s j => s.value j


end SharpPeriods.PuncturePeriods
