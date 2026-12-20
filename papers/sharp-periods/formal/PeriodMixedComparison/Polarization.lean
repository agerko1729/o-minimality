module

public import PeriodMixedComparison.Filtrations

@[expose] public section

/-!
# Transport of the specified graded polarizations
-/

namespace SharpPeriods.MixedComparison

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods GeometricComparison HodgeBundles HodgeComparison

set_option autoImplicit false

noncomputable section

/-!
## Betti flags independent of the algebraic presentation
-/

section cFlags

open scoped Classical Topology AlgebraicGeometry Schemes
variable {S : Schemes.Space} {M N L : S.left.Modules} {U : S.left.Opens}
variable [Smooth S.hom] {P : Pair S} {D E : Image P} {A : D.M ≅ E.M}
variable {l : ℕ} {depth : Fin l → ℕ}
variable (P l)
abbrev V (x : Schemes.Point S) := P.space.V P.degree x

structure Flags where
  W : ∀ x, Fin (l+1) → Submodule ℂ (V P x)
  G : ∀ x, ℤ → Submodule ℂ (V P x)
  H : ∀ x, Fin l → ℕ → Submodule ℂ (V P x)

variable {P l}

def flags (B : Bifiltered D.F depth) : Flags P l where
  W x i := (B.W i).space D.identify x
  G x j := (B.G j).space D.identify x
  H x i j := (B.H i j).space D.identify x

theorem Flags.eq {R T : Flags P l} (a : R.W = T.W) (b : R.G = T.G) (c : R.H = T.H) : R = T := by
  cases R; cases T; cases a; cases b; cases c; rfl

theorem flags_eq (h : IsComparison E D A) (B : Bifiltered D.F depth) :
    flags (transport h B) = flags B := by
  apply Flags.eq
  · exact funext fun x => funext fun i => weight h B x i
  · exact funext fun x => funext fun j => hodge h B x j
  · exact funext fun x => funext fun i => funext fun j => induced h B x i j

namespace Flags
variable (T : Flags P l)
open Hodge.Decomposition

abbrev high (x) (i : Fin l) := T.W x i.succ
abbrev low (x) (i : Fin l) := (T.W x i.castSucc).comap (T.high x i).subtype
abbrev grade (x) (i : Fin l) := T.high x i ⧸ T.low x i

def cls (x) (i : Fin l) (v : V P x) : T.grade x i :=
  if h : v ∈ T.high x i then (T.low x i).mkQ ⟨v,h⟩ else 0

structure Polarization (depth : Fin l → ℕ) where
  first : ∀ x, T.W x 0 = ⊥
  last : ∀ x, T.W x (Fin.last l) = ⊤
  H : ∀ x i, HodgeStructure (T.grade x i) (depth i)
  induced : ∀ x i j, j ≤ depth i+1 → ∀ v : T.high x i,
    v.val ∈ T.H x i j ↔ (T.low x i).mkQ v ∈ (H x i).pure.tail j
  flat : ∀ i x, ∀ a ∈ P.germs x, ∀ b ∈ P.germs x, a x ∈ T.high x i → b x ∈ T.high x i →
    ∀ᶠ y in 𝓝 x, (H y i).B ((H y i).conjugate (T.cls y i (a y))) (T.cls y i (b y)) =
      (H x i).B ((H x i).conjugate (T.cls x i (a x))) (T.cls x i (b x))
end Flags

def expose (B : Bifiltered D.F depth) :
    Hodge.Decomposition.Graded D.identify B ≃ (flags B).Polarization depth where
  toFun t := ⟨t.first,t.last,t.H,t.induced,t.flat⟩
  invFun t := ⟨t.first,t.last,t.H,t.induced,t.flat⟩
  left_inv _ := rfl
  right_inv _ := rfl

end cFlags

/-!
## Transport of the specified graded polarizations
-/

section cPolar

open scoped Classical Topology AlgebraicGeometry Schemes
variable {S : Schemes.Space} {M N L : S.left.Modules} {U : S.left.Opens}
variable [Smooth S.hom] {P : Pair S} {D E : Image P} {A : D.M ≅ E.M}
variable {l : ℕ} {depth : Fin l → ℕ}
open Hodge.Decomposition
abbrev Data (P : Pair S) (depth : Fin l → ℕ) := Σ T : Flags P l, T.Polarization depth

def data {B : Bifiltered D.F depth} (t : Graded D.identify B) : Data P depth :=
  ⟨flags B,expose B t⟩

theorem data_injective {B : Bifiltered D.F depth} : Injective (data (B := B)) := by
  intro a b h
  exact (expose B).injective (eq_of_heq (Sigma.mk.inj h).2)

variable {B : Bifiltered D.F depth} {B' : Bifiltered E.F depth} (t : Graded D.identify B)

def shift {T R : Flags P l} (e : T = R) (v : T.Polarization depth) : R.Polarization depth := e ▸ v

theorem shift_eq {T R : Flags P l} (e : T = R) (v : T.Polarization depth) :
    (⟨R,shift e v⟩ : Data P depth) = ⟨T,v⟩ := by cases e; rfl

def carry (e : flags B = flags B') : Graded E.identify B' :=
  (expose B').symm (shift e (expose B t))

theorem carry_eq (e : flags B = flags B') : data (carry t e) = data t := by
  unfold data carry
  rw [Equiv.apply_symm_apply]
  exact shift_eq e (expose B t)

theorem unique_polarization (e : flags B = flags B') :
    ∃! s : Graded E.identify B', data s = data t :=
  ⟨carry t e,carry_eq t e,fun _ hs => data_injective (hs.trans (carry_eq t e).symm)⟩

def polarization (h : IsComparison E D A) : Graded E.identify (transport h B) :=
  carry t (flags_eq h B).symm

theorem preserved (h : IsComparison E D A) : data (polarization t h) = data t :=
  carry_eq t _

theorem graded (h : IsComparison E D A) (g : D.Graded) : E.Graded := by
  obtain ⟨l,d,b,⟨t⟩⟩ := g
  exact ⟨l,d,transport h b,⟨polarization t h⟩⟩

end cPolar

end
end SharpPeriods.MixedComparison
