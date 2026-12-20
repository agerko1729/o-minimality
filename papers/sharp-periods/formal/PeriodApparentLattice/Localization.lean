module

public import PeriodApparentLattice.Restriction

@[expose] public section

/-!
# Localization of the preserved lattice
-/

namespace SharpPeriods.ApparentLattice

open Set Function Filter

set_option autoImplicit false

noncomputable section

/-!
## Bounds on poles of repeated covariant derivatives
-/

section lBound

open ApparentDivisor
open scoped Classical
variable {A M : Type} [CommRing A] [Algebra ℂ A] [IsNoetherianRing A] [AddCommGroup M] [Module A M]
  {n : ℕ} {t : Fin n → A} (d : Fin n → Derivation ℂ A A) (F : FormalConnection.Flat A M)

def Bounded (v : Fin n → ℂ) (p : A) (k : ℕ) (e : Set M) :=
  ∀ x ∈ e, ∀ j : ℕ, p^k • (F.apply (direction d v))^[j] (p^k • x) ∈ Submodule.span A e

variable {d}
theorem common (h : Variation.Coordinates t d) {p : A} {k : ℕ} (hi : Injective (fun x : M => p^k • x))
    (s : Finset (Fin n → ℂ)) (hs : Submodule.span ℂ (s : Set (Fin n → ℂ)) = ⊤)
    (e : Set M) (he : e.Finite) (hb : ∀ v ∈ s, Bounded d F v p k e) :
    ∃ L : Submodule A M, L.FG ∧ stable F L = ⊤ ∧ ∀ x ∈ e, p^k • x ∈ L := by
  let u : M →ₗ[A] M := LinearMap.lsmul A M (p^k)
  let P := (Submodule.span A e).comap u
  have hp : P.FG := (Submodule.fg_map_iff u hi).mp
    ((Submodule.fg_span he).of_le (Submodule.map_comap_le _ _))
  let f := fun v : s => operator F (direction d v.val)
  have hl (v : s) : Submodule.span A (u '' e) ≤ (f v).localPart := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (f v).local_of_bound hp (u x) (hb v.val v.prop x hx)
  obtain ⟨L,hle,hL,hf⟩ := finite f (fun i j => commute F h i j) _ (Submodule.fg_span (he.image u)) hl
  exact ⟨L,hL,stable_all F L h hs (fun v hv => hf ⟨v,hv⟩),fun x hx => hle (Submodule.subset_span ⟨x,hx,rfl⟩)⟩

end lBound

/-!
## Differential stability restores the entire localized module
-/

section lSpan

open ApparentDivisor RationalEtale RationalFunctions
open scoped Classical
variable {A B M : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Algebra.FormallyEtale A B]
  [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
  {n : ℕ} {t : Fin n → A} {d : Fin n → Derivation ℂ A A}
  (F : FormalConnection.Flat B M) (L : Submodule A M)

def absorbs (t : Fin n → A) (P : Submodule A M) : Ideal (Poly n) where
  carrier := {f | ∀ x : M, read t f • x ∈ P}
  zero_mem' := by intro x; rw [map_zero,zero_smul]; exact P.zero_mem
  add_mem' := by intro a b ha hb x; rw [map_add,add_smul]; exact P.add_mem (ha x) (hb x)
  smul_mem' := by intro a b hb x; rw [smul_eq_mul,map_mul,mul_smul]; exact P.smul_mem _ (hb x)

theorem localized_span (h : Variation.Coordinates t d) (hs : stable (scalars A F) L = ⊤)
    {e : Set M} (he : Submodule.span B e = ⊤) {p : Poly n} (hp : p ≠ 0)
    (hm : ∀ x ∈ e, read t p • x ∈ L) : Submodule.span B (L : Set M) = ⊤ := by
  let P := Submodule.span B (L : Set M)
  let I := absorbs t (P.restrictScalars A)
  have ha : p ∈ I := by
    let u := LinearMap.lsmul B M (algebraMap A B (read t p))
    have hu : Submodule.span B e ≤ P.comap u := Submodule.span_le.mpr fun x hx => by
      change algebraMap A B (read t p) • x ∈ P
      rw [IsScalarTower.algebraMap_smul]
      exact Submodule.subset_span (hm x hx)
    rw [he] at hu
    intro x
    rw [← IsScalarTower.algebraMap_smul B]
    exact hu trivial
  have hn : I ≠ ⊥ := fun hh => hp (by rwa [hh,Submodule.mem_bot] at ha)
  have hd (i : Fin n) : (operator F (prolong A B (d i))).Stable P := by
    apply Operator.stable_span
    exact fun x hx => Submodule.subset_span
      ((show d i ∈ stable (scalars A F) L from hs.symm ▸ Submodule.mem_top) x hx)
  have hh : I = ⊤ := RationalSections.simple I hn fun i q hq x => by
    rw [← RationalSections.read_deriv h]
    have hv : (scalars A F).apply (d i) (read t q • x) ∈ P := hd i _ (hq x)
    rw [(scalars A F).leibniz] at hv
    simpa only [add_sub_cancel_right,Submodule.restrictScalars_mem] using P.sub_mem hv (hq ((scalars A F).apply (d i) x))
  have ho : 1 ∈ I := hh.symm ▸ Submodule.mem_top
  apply top_unique
  intro x _
  simpa only [map_one,one_smul,Submodule.restrictScalars_mem] using ho x

end lSpan

/-!
## Localization of the preserved lattice
-/

section lAway

open scoped Classical
variable {A B M : Type} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]

theorem localizes (s : Submonoid A) [IsLocalization s B] (L : Submodule A M)
    (h : Submodule.span B (L : Set M) = ⊤) : IsLocalizedModule s L.subtype := by
  have he (x : M) : ∃ a : s, (a.val : A) • x ∈ L := by
    have hx : x ∈ Submodule.span B (L : Set M) := h.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨1,by simpa using hx⟩
    | zero => exact ⟨1,by simp⟩
    | add x y _ _ ih ij =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb⟩ := ij
      refine ⟨a*b,?_⟩
      change (a.val*b.val) • (x+y) ∈ L
      rw [smul_add,mul_smul,mul_smul,smul_comm a.val b.val x]
      exact L.add_mem (L.smul_mem _ ha) (L.smul_mem _ hb)
    | smul c x _ ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨⟨b,y⟩,hy⟩ := IsLocalization.surj s c
      refine ⟨a*y,?_⟩
      change (a.val*y.val) • (c • x) ∈ L
      rw [mul_smul,← IsScalarTower.algebraMap_smul B y.val,← mul_smul,mul_comm,hy,
        IsScalarTower.algebraMap_smul,smul_comm]
      exact L.smul_mem _ ha
  constructor
  · intro a
    rw [Module.End.isUnit_iff]
    change Bijective fun x : M => a.val • x
    simpa only [IsScalarTower.algebraMap_smul] using (IsLocalization.map_units B a).smul_bijective (β := M)
  · intro x
    obtain ⟨a,ha⟩ := he x
    exact ⟨⟨⟨_,ha⟩,a⟩,rfl⟩
  · intro x y hxy
    exact ⟨1,congrArg _ (Subtype.ext hxy)⟩

end lAway

end
end SharpPeriods.ApparentLattice
