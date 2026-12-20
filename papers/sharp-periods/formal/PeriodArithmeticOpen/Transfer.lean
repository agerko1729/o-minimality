module

public import PeriodArithmeticOpen.Prime
public import PeriodIntegralModels.Theorem

@[expose] public section

/-!
# Mapping algebraic flat systems into a field
-/

namespace SharpPeriods.ArithmeticOpen

open Set Function Filter Arithmetic

set_option autoImplicit false

noncomputable section

/-!
## Coordinate change for integral models
-/

section oClosed

open RowEquation Horizontal.Principal
variable {R K : Type} [CommRing R] [Field K] {m n r : ℕ}
    (X : Fin m → RowEquation R r) (D : SharpPeriods.Lattice.Calculus K (Fin n))
    (A : Fin n → Matrix (Fin r) (Fin r) K) (f : R →+* K) (t : Fin m → K)

def Maps := ∀ i x, (ofField D A i).op (send f x) = ∑ j, D.diff i (t j) • send f ((X j).op x)

variable (Q : IntegralModels.Model X) (h : Maps X D A f t)

include Q h in
theorem transfer (S : Subring K) (hi : MapsTo f Q.A S) (ht : ∀ j, t j ∈ S)
    (i : Fin n) (hY : (ofField D A i).Closed S)
    {p : ℕ} (hp : p.Prime) (hn : ∀ k, ∃ l, (Q.rows k).Kills p (p*l))
    (hz : ∀ j, ((Descent.restricted hY.derivative).modPrime p).op^[p] (residue S p ⟨t j,ht j⟩) = 0) :
    ∃ k, IntegralModels.Vanishes (ofField D A i) S p (p*k) := by
  let Y := ofField D A i
  let Z := Y.restrict hY
  let g : Q.A →+* S := (f.comp Q.A.subtype).codRestrict S fun x => hi x.2
  let v := fun j => (⟨t j,ht j⟩ : S)
  let a := fun j => Z.E.op (v j)
  have he (x) : Z.op (send g x) = ∑ j, a j • send g ((Q.rows j).op x) := by
    have ho (j y) : send Q.A.subtype ((Q.rows j).op y) = (X j).op (send Q.A.subtype y) :=
      ((X j).inclusion (Q.closed j)).action y
    have hr (y : Fin r → Q.A) : send S.subtype (send g y) = send f (send Q.A.subtype y) := rfl
    have hh : send S.subtype (Z.op (send g x)) = send S.subtype (∑ j, a j • send g ((Q.rows j).op x)) := by
      rw [(Y.inclusion hY).action,hr,map_sum]
      simp only [send_smul,hr,ho]
      exact h i (send Q.A.subtype x)
    exact funext fun b => Subtype.ext (congrFun hh b)
  obtain ⟨k,hk⟩ := pull_kills Q.rows Z g a he Q.commutes hp v (fun _ => rfl) hz hn
  exact ⟨k,(IntegralModels.kills_iff hY).mp hk⟩

end oClosed

/-!
## Arithmeticity after specialization into an ordinary differential field
-/

section oArith

open RowEquation Horizontal.Principal
variable {R K : Type} [CommRing R] [Field K] {m n r : ℕ}
    (X : Fin m → RowEquation R r) (D : SharpPeriods.Lattice.Calculus K (Fin n))
    (A : Fin n → Matrix (Fin r) (Fin r) K) (f : R →+* K) (t : Fin m → K)
variable [Algebra (FunctionField n) K] {d : ℕ} (E : Descent.Basis (FunctionField n) K d)
  (he : Descent.Extends D ordinary)

include E he in
theorem uniform (Q : IntegralModels.Model X) (h : Maps X D A f t) :
    ∃ S : Subring K, Generated S ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ i, ∃ k, IntegralModels.Vanishes (ofField D A i) S p (p*k) := by
  obtain ⟨s,hs,hd⟩ := Descent.detect_family t (fun i => Descent.extension_detected E he (t i))
  let g := fun x : Fin n × Fin r × Fin r => A x.1 x.2.1 x.2.2
  obtain ⟨c,hc⟩ := Q.fg
  let u := s ∪ f '' (c : Set R) ∪ range g
  obtain ⟨S,hS,hD,hi⟩ := Descent.stable_extension E he u ((hs.union (c.finite_toSet.image f)).union (finite_range _))
  have hs' : s ⊆ S := fun _ hx => hi (.inl (.inl hx))
  have hf : Q.A ≤ S.comap f := by
    rw [← hc,Subring.closure_le]
    exact fun x hx => hi (.inl (.inr ⟨x,hx,rfl⟩))
  have ht (i) : t i ∈ S := (hd i S hs').1
  have hA (i) : (ofField D A i).Closed S := ⟨hD i,fun a b => hi (.inr ⟨(i,a,b),rfl⟩)⟩
  refine ⟨S,hS,?_⟩
  filter_upwards [Q.kills] with p hp hpr i
  exact transfer X D A f t Q h S hf ht i (hA i) hpr (hp hpr)
    (fun j => Descent.Detects.prime hs' (hD i) (x := ⟨_,ht j⟩) (hd j) hpr)

variable {M : Type} [AddCommGroup M] [Module K M] (B : Descent.Connection D M) (v : Descent.Basis K M r)

include E he in
theorem arithmetic (Q : IntegralModels.Model X) (h : Maps X D (B.matrix v) f t) : B.Arithmetic v := by
  obtain ⟨S,hS,hp⟩ := uniform X D _ f t E he Q h
  refine ⟨S,hS,?_⟩
  filter_upwards [hp] with p h' hpr i
  obtain ⟨k,hk⟩ := h' hpr i
  refine ⟨k,fun a b => ?_⟩
  rw [B.eqn,Descent.vec,LinearEquiv.apply_symm_apply]
  exact hk a b

end oArith

/-!
## Mapping algebraic flat systems into a field
-/

section oMaps

open RowEquation AlgebraicBundle
variable {R K : Type} [CommRing R] [Algebra ℂ R] [Field K] [Algebra ℂ K] {m n r : ℕ}
    {u : Fin m → R} {d : Fin m → Derivation ℂ R R} (Y : Fin m → Matrix (Fin r) (Fin r) R)
    (D : SharpPeriods.Lattice.Calculus K (Fin n)) (A : Fin n → Matrix (Fin r) (Fin r) K)
    (f : R →ₐ[ℂ] K)

theorem maps (hc : Variation.Coordinates u d) (hs : FieldPoint.ComplexLinear D)
    (hA : ∀ i j k, A i j k = ∑ t, D.diff i (f (u t)) * f (Y t j k)) :
    Maps (IntegralModels.row d Y) D A f.toRingHom (f ∘ u) := by
  intro i x
  let a := fun j => D.diff i (f (u j))
  funext b
  rw [Finset.sum_apply]
  change D.diff i (f (x b)) + ∑ k, f (x k) * A i k b =
    ∑ j, a j * f (d j (x b) + ∑ k, x k * Y j k b)
  have he : D.diff i (f (x b)) = ∑ j, a j * f (d j (x b)) :=
    Fields.decompose d (FieldPoint.vectorField D hs i) f hc _
  simp only [hA,he,a,map_add,map_sum,map_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

end oMaps

end
end SharpPeriods.ArithmeticOpen
