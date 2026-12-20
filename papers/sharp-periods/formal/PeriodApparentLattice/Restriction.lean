module

public import PeriodAlgebraicBundle.Fields
public import PeriodApparentLattice.Finite

@[expose] public section

/-!
# Restricting a flat connection to an invariant submodule
-/

namespace SharpPeriods.ApparentLattice

open Set Function Filter

set_option autoImplicit false

noncomputable section

/-!
## Restriction of scalars along a formally étale map
-/

section lRestrict

open AlgebraicBundle.Fields
open scoped Classical
variable (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Algebra.FormallyEtale A B]

theorem related (D : Derivation ℂ A A) (x : A) :
    Variation.Localization.prolong A B D (algebraMap A B x) = algebraMap A B (D x) :=
  Variation.Localization.related A B D x

def prolong : Derivation ℂ A A →ₗ[A] Derivation ℂ B B where
  toFun := Variation.Localization.prolong A B
  map_add' D E := determined (K := A) fun x => by simp only [Derivation.add_apply,related,map_add]
  map_smul' a D := determined (K := A) fun x => by
    simp only [Derivation.smul_apply,related,smul_eq_mul,map_mul,Algebra.smul_def,RingHom.id_apply]

theorem prolong_eq (D : Derivation ℂ A A) (x : A) :
    prolong A B D (algebraMap A B x) = algebraMap A B (D x) := related A B D x

theorem prolong_bracket (D E G : Derivation ℂ A A) (h : ∀ x, G x = D (E x) - E (D x)) (x : B) :
    prolong A B G x = prolong A B D (prolong A B E x) - prolong A B E (prolong A B D x) := by
  have he : prolong A B G = Variation.Coordinates.commutator (prolong A B D) (prolong A B E) := by
    apply determined (K := A)
    intro y
    change prolong A B G _ = prolong A B D (prolong A B E _) - prolong A B E (prolong A B D _)
    rw [prolong_eq,prolong_eq,prolong_eq,prolong_eq,prolong_eq,h,map_sub]
  exact congrArg (fun D : Derivation ℂ B B => D x) he

variable {B} {M : Type} [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
  (F : FormalConnection.Flat B M)

def scalars : FormalConnection.Flat A M where
  apply := (F.apply.restrictScalars A).comp (prolong A B)
  leibniz D a x := by
    change F.apply (prolong A B D) (a • x) = _
    rw [← IsScalarTower.algebraMap_smul B a,F.leibniz,prolong_eq,IsScalarTower.algebraMap_smul,
      IsScalarTower.algebraMap_smul]
    rfl
  bracket D E G h := F.bracket _ _ _ (prolong_bracket A B D E G h)

end lRestrict

/-!
## Restricting a flat connection to an invariant submodule
-/

section lSub

open ApparentDivisor
open scoped Classical
variable {A M : Type} [CommRing A] [Algebra ℂ A] [AddCommGroup M] [Module A M]
  (F : FormalConnection.Flat A M) (L : Submodule A M)

def operator (D : Derivation ℂ A A) : Operator A M := ⟨F.apply D,D,F.leibniz D⟩

def stable : Submodule A (Derivation ℂ A A) where
  carrier := {D | (operator F D).Stable L}
  zero_mem' := by intro x hx; change F.apply 0 x ∈ L; rw [map_zero]; exact L.zero_mem
  add_mem' := by
    intro D E hD hE x hx
    change F.apply (D+E) x ∈ L
    rw [map_add]; exact L.add_mem (hD _ hx) (hE _ hx)
  smul_mem' := by
    intro a D hD x hx
    change F.apply (a • D) x ∈ L
    rw [map_smul]; exact L.smul_mem _ (hD _ hx)

variable {n : ℕ} {t : Fin n → A} {d : Fin n → Derivation ℂ A A}
theorem stable_all (h : Variation.Coordinates t d) {s : Set (Fin n → ℂ)} (hs : Submodule.span ℂ s = ⊤)
    (hd : ∀ v ∈ s, direction d v ∈ stable F L) : stable F L = ⊤ := by
  have he : Submodule.span ℂ s ≤ ((stable F L).restrictScalars ℂ).comap (direction d) :=
    Submodule.span_le.mpr hd
  rw [hs] at he
  have hi (i : Fin n) : d i ∈ stable F L := by
    rw [← direction_single d i]; exact he trivial
  apply top_unique
  intro D _
  rw [AlgebraicBundle.Fields.expand h D]
  exact (stable F L).sum_mem fun i _ => (stable F L).smul_mem _ (hi i)

def restrict (h : stable F L = ⊤) : FormalConnection.Flat A L where
  apply := {
    toFun D := {
      toFun x := ⟨F.apply D x.val, (show D ∈ stable F L from h.symm ▸ Submodule.mem_top) _ x.prop⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' _ _ := Subtype.ext (map_add _ _ _) }
    map_add' D E := AddMonoidHom.ext fun x => Subtype.ext (congrArg (fun G : M →+ M => G x.val) (map_add F.apply D E))
    map_smul' a D := AddMonoidHom.ext fun x => Subtype.ext (congrArg (fun G : M →+ M => G x.val) (map_smul F.apply a D)) }
  leibniz D a x := Subtype.ext (F.leibniz D a x.val)
  bracket D E G h' x := Subtype.ext (F.bracket D E G h' x.val)

theorem constant_dir (h : Variation.Coordinates t d) (v : Fin n → ℂ) (i : Fin n) :
    direction d v (t i) = algebraMap ℂ A (v i) := by
  simp [direction_apply,h.dual,Algebra.smul_def]

theorem commute (h : Variation.Coordinates t d) (v w : Fin n → ℂ) :
    Function.Commute (F.apply (direction d v)) (F.apply (direction d w)) := by
  have hb : Variation.Coordinates.commutator (direction d v) (direction d w) = 0 := by
    apply h.separates
    intro i
    change direction d v (direction d w (t i)) - direction d w (direction d v (t i)) = 0
    simp only [constant_dir h,Derivation.map_algebraMap, sub_self]
  exact F.commutes _ _ (fun a => sub_eq_zero.mp (congrArg (fun D : Derivation ℂ A A => D a) hb))

end lSub

end
end SharpPeriods.ApparentLattice
