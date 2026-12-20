module

public import PeriodIntegralModels.Purity
public import PeriodKatz.NilPull
public import PeriodKatz.NoSlope

@[expose] public section

/-!
# Recovering uniform divisibility on all components at once
-/

namespace SharpPeriods.IntegralModels

open Set Function Filter Arithmetic

set_option autoImplicit false

noncomputable section

/-!
## Injectivity of simultaneous specialization at almost all primes
-/

section iDiag

open scoped Classical
variable {R ι : Type} [CommRing R] [Fintype ι] {K : ι → Type} [∀ i, CommRing (K i)]
  (f : ∀ i, R →+* K i) (A : Subring R)

def diag : R →+* (∀ i, K i) := RingHom.pi f

def corner (i : ι) : ∀ j, K j := fun j => if i = j then 1 else 0

theorem product (hA : Generated A) :
    ∃ B : Subring (∀ i, K i), Generated B ∧ ∀ x, (∀ i, x i ∈ A.map (f i)) → x ∈ B := by
  let g := (diag f).comp A.subtype
  obtain ⟨s,hs⟩ := hA.image g
  let B := Subring.closure ((s : Set _) ∪ range (corner (K := K)))
  refine ⟨B,Generated.of_finite (s.finite_toSet.union (finite_range _)),fun x hx => ?_⟩
  choose y hy he using hx
  have hv : x = ∑ i, corner i * diag f (y i) := by
    funext j
    simp [corner,diag,Finset.sum_apply,ite_mul,he]
  rw [hv]
  apply B.sum_mem
  intro i _
  have h : diag f (y i) ∈ Subring.closure (s : Set _) := hs.symm ▸ (show diag f (y i) ∈ g.range from ⟨⟨y i,hy i⟩,rfl⟩)
  exact B.mul_mem (Subring.subset_closure (.inr (mem_range_self _))) (Subring.closure_mono subset_union_left h)

theorem joint (hA : Generated A) (hi : Injective (diag f)) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ a ∈ A,
      (∀ i, ∃ z ∈ A.map (f i), f i a = (p : K i) * z) → ∃ z ∈ A, a = (p:R)*z := by
  let g := (diag f).comp A.subtype
  obtain ⟨B,hB,h⟩ := product f A hA
  filter_upwards [saturation (hA.image g) hB] with p hp hpr a ha he
  choose z hz hw using he
  have hh : diag f a = (p : ∀ i, K i)*z := funext hw
  have hg : z ∈ g.range := hp hpr z (h z hz) (hh ▸ (show diag f a ∈ g.range from ⟨⟨a,ha⟩,rfl⟩))
  obtain ⟨w,rfl⟩ := hg
  exact ⟨w.val,w.property,hi (by rw [map_mul,map_natCast]; exact hh)⟩

end iDiag

/-!
## Testing nilpotence in an arbitrary stable integral model
-/

section iLocal

open scoped Classical
open RowEquation
variable {R K : Type} [CommRing R] [CommRing K] {r : ℕ}
  (X : RowEquation R r) (A : Subring R) (p k : ℕ)

def Vanishes := ∀ i j, ∃ x ∈ A, (X.op^k) (Pi.single i 1) j = (p:R)*x

def Global := ∃ S : Subring R, Generated S ∧ ∀ᶠ p : ℕ in atTop, p.Prime → ∃ m, Vanishes X S p (p*m)

variable {X A p k} {Y : RowEquation K r} {g : R →+* K}

theorem maps (h : X.Maps Y g) (k : ℕ) (i j : Fin r) :
    g ((X.op^k) (Pi.single i 1) j) = (Y.op^k) (Pi.single i 1) j := by
  have he := h.powers k (Pi.single i 1)
  rw [send_basis] at he
  exact congrFun he j

theorem contained (h : X.Closed A) (k : ℕ) (i j : Fin r) : (X.op^k) (Pi.single i 1) j ∈ A := by
  rw [← maps (X.inclusion h)]
  exact ((X.restrict h).op^k) (Pi.single i 1) j |>.property

theorem kills_iff (h : X.Closed A) : (X.restrict h).Kills p k ↔ Vanishes X A p k := by
  constructor
  · intro he i j
    obtain ⟨a,ha⟩ := (residue_zero ..).mp (congrFun (he i) j)
    refine ⟨a.val,a.property,?_⟩
    rw [← maps (X.inclusion h)]
    exact congrArg Subtype.val ha
  intro he i
  funext j
  obtain ⟨a,ha,he⟩ := he i j
  refine (residue_zero ..).mpr ⟨⟨a,ha⟩,Subtype.ext ?_⟩
  exact (maps (X.inclusion h) ..).trans he

theorem Vanishes.mono (h : Vanishes X A p k) (ha : X.Closed A) {l : ℕ} (hl : k ≤ l) :
    Vanishes X A p l := (kills_iff ha).mp (((kills_iff ha).mpr h).mono hl)

theorem Global.any (h : Global X) (hg : Generated A) (hc : X.Closed A) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∃ k, Vanishes X A p (p*k) := by
  obtain ⟨S,hs,hn⟩ := h
  filter_upwards [saturation hg hs,hn] with p hp hv hpr
  obtain ⟨k,hk⟩ := hv hpr
  refine ⟨k,fun i j => ?_⟩
  obtain ⟨u,hu,he⟩ := hk i j
  exact ⟨u,hp hpr u hu (he ▸ contained hc (p*k) i j),he⟩

theorem image_closed (h : X.Maps Y g) (hc : X.Closed A) : Y.Closed (A.map g) :=
  ⟨fun _ ⟨u,hu,he⟩ => ⟨_,hc.derivative hu,(h.derivative u).trans (congrArg Y.E.op he)⟩,
    fun i j => ⟨_,hc.matrix i j,h.matrix i j⟩⟩

theorem image_generated (h : Generated A) (f : R →+* K) : Generated (A.map f) := by
  have he : (f.comp A.subtype).range = A.map f := by
    ext z
    exact ⟨fun ⟨x,hx⟩ => ⟨x.val,x.property,hx⟩,fun ⟨x,hx,he⟩ => ⟨⟨x,hx⟩,he⟩⟩
  rw [← he]
  exact h.image _

end iLocal

/-!
## Recovering uniform divisibility on all components at once
-/

section iGlobal

open scoped Classical
variable {R ι : Type} [CommRing R] [Fintype ι] {K : ι → Type} [∀ i, CommRing (K i)]
  (f : ∀ i, R →+* K i) {A : Subring R} {r : ℕ} (X : RowEquation R r) (Y : ∀ i, RowEquation (K i) r)

theorem recover (ha : Generated A) (hc : X.Closed A) (hi : Injective (diag f))
    (h : ∀ i, X.Maps (Y i) (f i)) (hg : ∀ i, Global (Y i)) : Global X := by
  refine ⟨A,ha,?_⟩
  have hm (i) := image_closed (h i) hc
  have hq := eventually_all.mpr (fun i => (hg i).any (image_generated ha (f i)) (hm i))
  filter_upwards [joint f A ha hi,hq] with p hp hs hpr
  choose c hu using fun i => hs i hpr
  let k := Finset.univ.sup c
  have hk (i) := (hu i).mono (hm i) (Nat.mul_le_mul_left p (Finset.le_sup (f := c) (Finset.mem_univ i)))
  refine ⟨k,fun a b => hp hpr _ (contained hc _ _ _) (fun i => ?_)⟩
  rw [maps (h i)]
  exact hk i a b

end iGlobal

end
end SharpPeriods.IntegralModels
