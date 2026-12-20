module

public import Mathlib.RingTheory.Filtration
public import PeriodBoundaryFlag.Ramification
public import PeriodCurveTest.Equivalence

@[expose] public section

/-!
# The standard lattice of convergent holomorphic germs
-/

namespace SharpPeriods.BoundaryLattice

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm

set_option autoImplicit false

noncomputable section

/-!
## Functoriality of normalized logarithmic lattices
-/

section d3norm

open SharpPeriods.Lattice
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {E : EulerOp R M} {D : EulerOp R N} {P : Submodule R M} {Q : Submodule R N} {S : Set ℚ}

/-- A set of allowed rational exponents. -/
def Separate (S : Set ℚ) := ∀ x∈S, ∀ y∈S, ∀ k : ℕ, 0<k → x≠y+k
theorem left_closed (a : ℚ) : Separate (Ico a (a+1)) := by
  intro x hx y hy k hk
  have : (1:ℚ)≤k := by exact_mod_cast hk
  exact ne_of_lt (by linarith [hx.2,hy.1])
theorem right_closed (a : ℚ) : Separate (Ioc a (a+1)) := by
  intro x hx y hy k hk
  have : (1:ℚ)≤k := by exact_mod_cast hk
  exact ne_of_lt (by linarith [hx.2,hy.1])
theorem zero_separate : Separate {0} := by
  rintro x rfl y rfl k hk
  exact ne_of_lt (by positivity)

def Tame (E : EulerOp R M) (S : Set ℚ) (P : Submodule R M) :=
  ∃ q : List ℚ, (∀x∈q,x∈S) ∧ E.Tame P q

structure Normal (E : EulerOp R M) (S : Set ℚ) (P : Submodule R M) : Prop where
  finite : P.FG
  full : Nearby.Full E.t P
  tame : Tame E S P

theorem Tame.stable (h : Tame E S P) : E.Stable P := h.choose_spec.2.stable

theorem Tame.mono (h : Tame E S P) {T : Set ℚ} (he : S⊆T) : Tame E T P :=
  ⟨h.choose,fun x hx=>he (h.choose_spec.1 x hx),h.choose_spec.2⟩

theorem Tame.push {f : M →ₗ[R] N} (h : Tame E S P) (ht : E.t=D.t) (hf : Semiconj f E.op D.op) :
    Tame D S (P.map f) := by
  have hr (q : List ℚ) : Semiconj f (E.run q) (D.run q) := by
    intro x
    induction q generalizing x with
    | nil => rfl
    | cons a q ih =>
      rw [EulerOp.run,EulerOp.run,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,ih,
        EulerOp.apply_step,EulerOp.apply_step,map_sub,map_smul,hf x,Subsingleton.elim E.constants D.constants]
  obtain ⟨q,hq,hs,he⟩ := h
  refine ⟨q,hq,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hs hx,hf x⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,he⟩ := he hx
  refine ⟨f y,⟨y,hy,rfl⟩,?_⟩
  change D.t • f y = _
  change E.t • y = _ at he
  rw [←ht,←map_smul,he,hr]

theorem Tame.lower {U : Submodule R M} (h : Tame E S P) (g : Tame E S U) (hd : Separate S)
    {j : ℕ} (hj : 0<j) (hu : Lattice.lower P (E.t^j) ≤ U) : Lattice.lower P (E.t^j) ≤ Lattice.lower U E.t := by
  obtain ⟨q,hq,h⟩ := h
  obtain ⟨p,hp,g⟩ := g
  have hv := Nearby.tame_shift h j
  intro x hx
  apply E.separate (E.lower_stable g.stable) p (q.map (·+(j:ℚ))) x _ (g.factors (hu hx))
    (lower_mono hu _ (hv.factors hx))
  rintro a ha b hb
  obtain ⟨d,hd',rfl⟩ := List.mem_map.mp hb
  exact hd a (hp a ha) d (hq d hd') j hj

theorem Tame.le {U : Submodule R M} (h : Tame E S P) (hp : P.FG) (g : Normal E S U)
    (hd : Separate S) (ht : Injective (fun x : M=>E.t • x)) : P≤U := by
  obtain ⟨j,hj⟩ := Nearby.uniform hp (fun x _ => g.full x)
  induction j with
  | zero => intro x hx;simpa only [pow_zero,one_smul] using hj (lower_mem _ _ hx)
  | succ j ih =>
    apply ih
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := h.lower g.tame hd (Nat.succ_pos _) hj (lower_mem _ _ hx)
    change E.t • y = E.t^(j+1) • x at he
    rw [pow_succ',mul_smul] at he
    change E.t^j • x ∈ U
    exact ht he ▸ hy

theorem Normal.unique {U : Submodule R M} (h : Normal E S P) (g : Normal E S U)
    (hd : Separate S) (ht : Injective (fun x : M=>E.t • x)) : P=U :=
  le_antisymm (h.tame.le h.finite g hd ht) (g.tame.le g.finite h hd ht)

theorem Normal.morphism {f : M →ₗ[R] N} (h : Normal E S P) (g : Normal D S Q)
    (hd : Separate S) (ht : Injective (fun x : N=>D.t • x))
    (he : E.t=D.t) (hf : Semiconj f E.op D.op) : P.map f ≤ Q :=
  (h.tame.push he hf).le (h.finite.map f) g hd ht

end d3norm

/-!
## A morphism into normalized residues is determined by its specialization
-/

section d3sep

open SharpPeriods.Lattice
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {E : EulerOp R M} {D : EulerOp R N} {P : Submodule R M} {Q : Submodule R N} {S : Set ℚ}

theorem Tame.deeper {U : Submodule R M} (h : Tame E S P) (g : Tame E S U)
    (hd : Separate S) (hu : P≤Lattice.lower U E.t) (k : ℕ) : P≤Lattice.lower U (E.t^(k+1)) := by
  induction k with
  | zero => simpa only [zero_add,pow_one] using hu
  | succ k ih =>
    obtain ⟨q,hq,h⟩ := h
    obtain ⟨p,hp,g⟩ := g
    let V := Lattice.lower U (E.t^(k+1))
    have hv := Nearby.tame_shift g (k+1)
    have he : Lattice.lower U (E.t^(k+1+1)) = Lattice.lower V E.t := by
      simpa only [pow_one] using (Nearby.lower_pow U E.t (k+1) 1).symm
    rw [he]
    intro x hx
    apply E.separate (E.lower_stable hv.stable) q _ x _ (lower_mono ih _ (h.factors hx)) (hv.factors (ih hx))
    rintro a ha b hb
    obtain ⟨d,hd',rfl⟩ := List.mem_map.mp hb
    exact hd a (hq a ha) d (hp d hd') (k+1) (Nat.succ_pos _)

end d3sep

/-!
## Faithful specialization by Krull separation
-/

section d3faith

open SharpPeriods.Lattice
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {E : EulerOp R M} {D : EulerOp R N} {P : Submodule R M} {Q : Submodule R N} {S : Set ℚ}

variable [IsNoetherianRing R] [IsLocalRing R]

theorem Tame.vanish {U : Submodule R M} (h : Tame E S P) (g : Tame E S U) (hp : U.FG)
    (ht : ¬IsUnit E.t) (hd : Separate S) (hu : P≤Lattice.lower U E.t) : P=⊥ := by
  let := Module.Finite.of_fg hp
  let I := Ideal.span {E.t}
  have hi : E.t∈I := Ideal.subset_span (mem_singleton _)
  have he := I.iInf_pow_smul_eq_bot_of_isLocalRing (M:=U) (Ideal.span_singleton_ne_top ht)
  apply bot_unique
  intro x hx
  let u : U := ⟨x,lower_le _ _ (hu hx)⟩
  have hz : u ∈ (⨅ n : ℕ, I^n • (⊤ : Submodule R U)) := by
    apply (Submodule.mem_iInf _).mpr
    intro n
    obtain ⟨y,hy,hye⟩ := h.deeper g hd hu n hx
    have hv : u = E.t^n • (⟨E.t • y,U.smul_mem _ hy⟩ : U) := by
      apply Subtype.ext
      change x = E.t^n • E.t • y
      rw [←mul_smul,←pow_succ]
      exact hye.symm
    rw [hv]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hi _) (Submodule.mem_top)
  rw [he] at hz
  exact congrArg Subtype.val hz

theorem Normal.faithful {f : M →ₗ[R] N} (h : Normal E S P) (g : Normal D S Q)
    (hd : Separate S) (ht : Injective (fun x : N=>D.t • x)) (hu : ¬IsUnit D.t)
    (he : E.t=D.t) (hf : Semiconj f E.op D.op) (hm : P.map f ≤ Lattice.lower Q D.t) : f=0 := by
  have hz := (h.tame.push he hf).vanish g.tame g.finite hu hd hm
  ext x
  obtain ⟨k,hk⟩ := h.full x
  have hh : f (E.t^k • x) = 0 := show f (E.t^k • x) ∈ (⊥ : Submodule R N) from hz ▸ ⟨_,hk,rfl⟩
  rw [map_smul,he] at hh
  change f x=0
  clear hk
  induction k with
  | zero => simpa using hh
  | succ k ih =>
    rw [pow_succ',mul_smul] at hh
    exact ih (ht (hh.trans (smul_zero _).symm))

end d3faith

/-!
## The standard lattice of convergent holomorphic germs
-/

section d3place

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r s : ℕ}

def place : BoundaryFlag.Place O ℂ where
  residue := origin
  surjective := ⟨fun a => ⟨constant a,rfl⟩⟩
  parameter := X
  prime := prime
  divides x := by
    constructor
    · intro hx
      by_cases h : x=0
      · rw [h];exact dvd_zero _
      obtain ⟨k,u,rfl⟩ := factor h
      cases k with
      | zero => simp only [pow_zero,mul_one] at hx; exact ((u.isUnit.map origin).ne_zero hx).elim
      | succ k => exact ⟨(u:O)*X^k,by rw [pow_succ];ring⟩
    rintro ⟨y,rfl⟩
    rw [map_mul,show origin X=0 from rfl,zero_mul]

def embed (r : ℕ) : Row O r →ₗ[O] Row K r where
  toFun := BoundaryFlag.inc O K r
  map_add' := map_add _
  map_smul' a x := ((BoundaryFlag.inc O K r).map_smulₛₗ a x).trans (IsScalarTower.algebraMap_smul K _ _)

theorem injective (r : ℕ) : Injective (embed r) := BoundaryFlag.injective O K r
abbrev red (r : ℕ) := place.map r
def standard (r : ℕ) := (embed r).range

theorem finite (r : ℕ) : (standard r).FG := by
  rw [standard,LinearMap.range_eq_map]
  exact Module.Finite.fg_top.map _

theorem full (r : ℕ) : Nearby.Full X (standard r) := by
  apply Nearby.full_of_span _ prime
  apply top_unique
  intro x _
  obtain ⟨a,y,ha,he⟩ := BoundaryFlag.rows_full (R:=O) (L:=K) r x
  have hm : inc a ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr ha
  apply (Submodule.smul_mem_iff _ hm).mp
  exact Submodule.subset_span ⟨y,he.symm⟩

theorem reduced (x : Row O r) : embed r x ∈ lower (standard r) X ↔ red r x=0 := by
  constructor
  · rintro ⟨_,⟨y,rfl⟩,he⟩
    have hh : X • y = x := injective r ((map_smul (embed r) X y).trans he)
    rw [←hh,(red r).map_smulₛₗ,show place.residue X=0 from rfl,zero_smul]
  intro hx
  choose y hy using fun i=>(place.divides (x i)).mp (congrFun hx i)
  have hh : x=X • y := funext hy
  rw [hh,map_smul]
  exact lower_mem _ _ ⟨_,rfl⟩

end d3place

end
end SharpPeriods.BoundaryLattice
