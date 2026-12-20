module

public import PeriodApparentLattice.Localization

@[expose] public section

/-!
# A finite flat differential lattice with the given localization
-/

namespace SharpPeriods.ApparentLattice

open Set Function Filter

set_option autoImplicit false

noncomputable section

/-!
## Countably many meromorphic rows with controlled transverse jets
-/

section lUniform

open ApparentDivisor
open scoped Classical
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra A B]
  (q : A) [IsLocalization.Away q B] {p : A} {D : Derivation ℂ A A}

omit [Algebra ℂ A] in
theorem clear {m : ℕ} (hq : q ∣ p^m) (b : B) :
    ∃ (l : ℕ) (a : A), algebraMap A B (p^l) * b = algebraMap A B a := by
  obtain ⟨c,hc⟩ := hq
  obtain ⟨j,x,hx⟩ := IsLocalization.Away.surj q b
  refine ⟨m*j,x*c^j,?_⟩
  rw [pow_mul,hc,mul_pow,map_mul,map_mul,map_pow,← hx]
  ring

variable {J : Type} [Countable J]
def Jets (p : A) (D : Derivation ℂ A A) (x : A →ₐ[ℂ] ℂ) (b : B) :=
  ∀ (l : ℕ) (a : A), algebraMap A B (p^l)*b = algebraMap A B a → ∀ i < l, x (D^[i] a) = 0

theorem lift_rows [Algebra.FiniteType ℂ A] {m : ℕ} (hq : q ∣ p^m) (h : Transverse p D)
    (b : ℕ → J → B)
    (he : ∀ x : A →ₐ[ℂ] ℂ, x p = 0 → x (D p) ≠ 0 → ∀ᶠ k : ℕ in atTop, ∀ j, Jets p D x (b k j)) :
    ∀ᶠ k : ℕ in atTop, ∀ j, ∃ a, b k j = algebraMap A B a := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  choose l a ha using fun k j => clear q hq (b k j)
  have hf := h.uniform l a (fun x hx hd => (he x hx hd).mono fun k hk j => hk j _ _ (ha k j))
  filter_upwards [hf] with k hk j
  obtain ⟨c,hc⟩ := hk j
  refine ⟨c,?_⟩
  have := IsLocalization.flat B (Submonoid.powers q)
  have hi := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B)
    (isRegular_iff_mem_nonZeroDivisors.mp (h.regular.pow (l k j)))
  apply hi
  change p^l k j • b k j = p^l k j • algebraMap A B c
  rw [Algebra.smul_def,Algebra.smul_def,ha,hc,map_mul]

end lUniform

/-!
## Extending a free system from transverse jet estimates
-/

section lSystem

open ApparentDivisor RationalFunctions RationalEtale
open scoped Classical
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Algebra.FormallyEtale A B]
  {n r : ℕ} {t : Fin n → A} (d : Fin n → Derivation ℂ A A)
  (F : FormalConnection.Flat B (Fin r → B)) (q : A)

def term (v : Fin n → ℂ) (p : A) (k j : ℕ) (i : Fin r) : Fin r → B :=
  p^k • ((scalars A F).apply (direction d v))^[j] (p^k • Pi.basisFun B (Fin r) i)

def Apparent :=
  ∀ (p : A) (m : ℕ), q ∣ p^m → ∀ (v : Fin n → ℂ) (x : A →ₐ[ℂ] ℂ), x p = 0 → x (direction d v p) ≠ 0 →
    ∀ᶠ k : ℕ in atTop, ∀ (j : ℕ) (i b : Fin r), Jets p (direction d v) x (term d F v p k j i b)

variable [IsLocalization.Away q B] [Algebra.Smooth ℂ A]

theorem bounded (a : Apparent d F q) {v : Fin n → ℂ} {p : A} {m : ℕ} (hm : q ∣ p^m)
    (ht : Transverse p (direction d v)) :
    ∀ᶠ k : ℕ in atTop, Bounded d (scalars A F) v p k (range (Pi.basisFun B (Fin r))) := by
  have he := lift_rows q hm ht (fun k (u : ℕ × Fin r × Fin r) => term d F v p k u.1 u.2.1 u.2.2)
    (fun x hx hd => (a p m hm v x hx hd).mono fun _ hk u => hk u.1 u.2.1 u.2.2)
  filter_upwards [he] with k hk y hy j
  obtain ⟨i,rfl⟩ := hy
  change term d F v p k j i ∈ _
  let e := Pi.basisFun B (Fin r)
  rw [← e.sum_repr (term d F v p k j i)]
  apply Submodule.sum_mem
  intro b _
  obtain ⟨z,hz⟩ := hk (j,i,b)
  change term d F v p k j i b = algebraMap A B z at hz
  rw [show e.repr _ _ = term d F v p k j i b from Pi.basisFun_repr ..,hz,IsScalarTower.algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b,rfl⟩)

def Extends :=
  ∃ L : Submodule A (Fin r → B), L.FG ∧ stable (scalars A F) L = ⊤ ∧
    IsLocalizedModule (Submonoid.powers q) L.subtype

theorem extend (h : Variation.Coordinates t d) (hq : IsRegular q) (a : Apparent d F q) : Extends F q := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have := IsLocalization.flat B (Submonoid.powers q)
  obtain ⟨p,m,s,hp,hm,hs,ht⟩ := poly_shrink h hq
  obtain ⟨k,hk⟩ := (eventually_all.mpr (fun v : s => bounded d F q a hm (ht v.val v.prop))).exists
  let e := Pi.basisFun B (Fin r)
  have hi : Injective (fun x : Fin r → B => read t p ^ k • x) := fun x y hxy => funext fun j =>
    Module.Flat.isSMulRegular_of_nonZeroDivisors (isRegular_iff_mem_nonZeroDivisors.mp ((regular h hp).pow k))
      (congrFun hxy j)
  obtain ⟨L,hL,hf,he⟩ := common (scalars A F) h hi s hs (range e) (finite_range e) (fun v hv => hk ⟨v,hv⟩)
  refine ⟨L,hL,hf,localizes (B := B) _ L (localized_span F L h hf e.span_eq (pow_ne_zero k hp) ?_)⟩
  rwa [map_pow]

end lSystem

/-!
## A finite flat differential lattice with the given localization
-/

section lTheorem

open scoped Classical
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Algebra.FormallyEtale A B]
  {r : ℕ} (F : FormalConnection.Flat B (Fin r → B)) (q : A)

structure Extension where
  lattice : Submodule A (Fin r → B)
  finite : Module.Finite A lattice
  localizes : IsLocalizedModule (Submonoid.powers q) lattice.subtype
  connection : FormalConnection.Flat A lattice
  horizontal : ∀ D x, (connection.apply D x).val = F.apply (prolong A B D) x.val

theorem Extends.get (h : Extends F q) : Nonempty (Extension F q) := by
  obtain ⟨L,hL,hs,hl⟩ := h
  exact ⟨⟨L,Module.Finite.iff_fg.mpr hL,hl,restrict (scalars A F) L hs,fun _ _ => rfl⟩⟩

def Claims : Prop :=
  ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
    [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B] [Algebra.FormallyEtale A B]
    (q : A) [IsLocalization.Away q B], IsRegular q → ∀ (n r : ℕ)
    (t : Fin n → A) (d : Fin n → Derivation ℂ A A), Variation.Coordinates t d →
    ∀ F : FormalConnection.Flat B (Fin r → B), Apparent d F q → Nonempty (Extension F q)

theorem verified : Claims := by
  intro A B _ _ _ _ _ _ _ _ q _ hq n r t d hc F h
  exact (extend d F q hc hq h).get

end lTheorem

end
end SharpPeriods.ApparentLattice
