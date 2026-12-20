module

public import PeriodAlgebraicBundle.Traits
public import PeriodIntegralTraits.Lattice
public import PeriodKatz.NilPull
public import PeriodRationalTransport.Theorem

@[expose] public section

/-!
# The curve criterion from generic arithmeticity
-/

namespace SharpPeriods.IntegralTraits

open Set Function Filter Arithmetic CurveTest

set_option autoImplicit false

noncomputable section

/-!
## Pulling coordinate operators along a field point
-/

section uPull

open RowEquation
variable {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
  [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
  (T : Trait ℂ R L)
variable {K : Type} [CommRing K] [Algebra ℂ K] {n r : ℕ}
  {u : Fin n → K} {d : Fin n → Derivation ℂ K K}
  (Y : Fin n → Matrix (Fin r) (Fin r) K) (f : K →ₐ[ℂ] L)

def tangent : Derivation ℂ L L where
  toFun := T.diff.op
  map_add' := T.diff.op.map_add
  map_smul' c x := by
    rw [Algebra.smul_def,T.diff.product,T.scalar,zero_mul,zero_add,Algebra.smul_def]
    rfl
  map_one_eq_zero' := by change T.diff.op 1 = 0; simpa only [map_one] using T.scalar 1
  leibniz' x y := by
    change T.diff.op (x*y) = x*T.diff.op y + y*T.diff.op x
    rw [T.diff.product]; ring

def along (u : Fin n → K) := eqn T (T.matrix u Y f.toRingHom)

omit [IsDomain R] [IsDiscreteValuationRing R] [Algebra ℂ R] [IsScalarTower ℂ R L] [IsFractionRing R L] in
theorem act (hc : Variation.Coordinates u d) (x : Fin r → K) :
    (along T Y f u).op (send f.toRingHom x) =
      ∑ i, T.diff.op (f (u i)) • send f.toRingHom ((IntegralModels.row d Y i).op x) := by
  let a := fun i => T.diff.op (f (u i))
  funext j
  rw [Finset.sum_apply]
  change T.diff.op (f (x j)) + ∑ k, f (x k) * ∑ i, a i * f (Y i k j) =
    ∑ i, a i * f (d i (x j) + ∑ k, x k * Y i k j)
  have he : T.diff.op (f (x j)) = ∑ i, a i * f (d i (x j)) :=
    AlgebraicBundle.Fields.decompose d (tangent T) f hc _
  simp only [he,map_add,map_sum,map_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

end uPull

/-!
## Nilpotence along curves including maps with kernel
-/

section uNil

open RowEquation
variable {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
  [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
  (T : Trait ℂ R L)
variable {K : Type} [CommRing K] [Algebra ℂ K] {n r : ℕ}
  {u : Fin n → K} {d : Fin n → Derivation ℂ K K}
  (Y : Fin n → Matrix (Fin r) (Fin r) K) (f : K →ₐ[ℂ] L)
variable (hc : Variation.Coordinates u d) (Q : IntegralModels.Model (IntegralModels.row d Y))

include hc Q in
omit [IsDomain R] [IsDiscreteValuationRing R] [Algebra ℂ R] [IsScalarTower ℂ R L] [IsFractionRing R L] in
theorem nil (S : Subring L) (hg : MapsTo f Q.A S) (hz : ∀ j, f (u j) ∈ S)
    (hY : (along T Y f u).Closed S)
    (hper : ∀ p : ℕ, p.Prime → Periodic ((along T Y f u).restrict hY).E p) :
    (along T Y f u).Nil S := by
  let X := Q.rows
  let W := along T Y f u
  let Z := W.restrict hY
  let g : Q.A →+* S := (f.toRingHom.comp Q.A.subtype).codRestrict S fun x => hg x.2
  let v := fun j => (⟨f (u j),hz j⟩ : S)
  let a := fun j => Z.E.op (v j)
  have hp (x) : Z.op (send g x) = ∑ j, a j • send g ((X j).op x) := by
    have ho (j y) : send Q.A.subtype ((X j).op y) =
        (IntegralModels.row d Y j).op (send Q.A.subtype y) :=
      ((IntegralModels.row d Y j).inclusion (Q.closed j)).action y
    have he (y : Fin r → Q.A) : send S.subtype (send g y) = send f.toRingHom (send Q.A.subtype y) := rfl
    have ht : send S.subtype (Z.op (send g x)) = send S.subtype (∑ j, a j • send g ((X j).op x)) := by
      rw [(W.inclusion hY).action,he,map_sum]
      simp only [send_smul,he,ho]
      exact act T Y f hc (send Q.A.subtype x)
    exact funext fun b => Subtype.ext (congrFun ht b)
  apply W.nil_lift S hY
  filter_upwards [Q.kills] with p hk hprime
  exact RowEquation.pull_nil X Z g a hp Q.commutes hprime v (fun _ => rfl) (hper p hprime) (hk hprime)

include hc Q in
theorem spreads : (along T Y f u).Spreads (place R L) (algebraMap R L T.t) := by
  intro s w hs hr hw
  obtain ⟨b,hb⟩ := Q.fg
  let W := along T Y f u
  let e := fun j : Fin r × Fin r => W.A j.1 j.2
  let v := w ∪ f '' (b : Set _) ∪ range (f ∘ u) ∪ range e
  have hv : v.Finite := ((hw.union (b.finite_toSet.image _)).union (finite_range _)).union (finite_range _)
  obtain ⟨A,B,ht,ha,hi,hs',hv',⟨M⟩⟩ := spread T hs hr hv
  let t : A := ⟨_,ht⟩
  let S := away A t
  let F := M.puncture t (special T).nonzero
  have hW : W.Closed S := ⟨F.stable,fun i j => hv' (.inr ⟨(i,j),rfl⟩)⟩
  have hh : Q.A ≤ S.comap f.toRingHom := by
    rw [← hb,Subring.closure_le]
    exact fun x hx => hv' (.inl (.inl (.inr ⟨x,hx,rfl⟩)))
  have hz (j) : f (u j) ∈ S := hv' (.inl (.inr (mem_range_self _)))
  have hn : W.Nil S := nil T Y f hc Q S hh hz hW (fun _ h => F.periodic h)
  exact ⟨⟨A,hi,ha,ht,M.stable,hW,hn⟩,hs',fun _ hx => hv' (.inl (.inl (.inl hx)))⟩

end uNil

/-!
## The curve criterion from generic arithmeticity
-/

section uFinal

open scoped AlgebraicGeometry
open AlgebraicBundle
variable {K : Type} [CommRing K] [Algebra ℂ K] {n r : ℕ}
  {u : Fin n → K} {d : Fin n → Derivation ℂ K K}
  {Y : Fin n → Matrix (Fin r) (Fin r) K}

theorem test (hc : Variation.Coordinates u d) (h : Nonempty (IntegralModels.Model (IntegralModels.row d Y))) :
    CurveTest.Test u Y := by
  intro R L _ _ _ _ _ _ _ _ _ T f
  exact regular T _ (spreads T Y f hc h.some)

variable {X : Schemes.Space} [AlgebraicGeometry.Smooth X.hom] {M N : X.left.Modules}
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
  (F : Connection M) (G : Connection N)

theorem rational (h : WeylKatz.Bundle.Global F) : Rational F := by
  apply (rational_iff F).mpr
  intro C
  obtain ⟨Q,_⟩ := IntegralModels.chart C F h (finite_empty)
  exact test C.coordinates ⟨Q⟩

theorem origin (h : Origin F) : Rational F :=
  rational F (WeylKatz.Bundle.geometric F h)

theorem factor (e : RationalTransport.Factor F G) (hf : WeylKatz.Bundle.Global F)
    (hg : RegularSingular G) : Rational G ∧ DefinableFrames G :=
  ⟨e.rational (rational F hf) hg,e.frames (rational F hf) hg⟩

def Claims : Prop :=
  (∀ (K : Type) [CommRing K] [Algebra ℂ K] (n r : ℕ)
    (u : Fin n → K) (d : Fin n → Derivation ℂ K K) (Y : Fin n → Matrix (Fin r) (Fin r) K),
    Variation.Coordinates u d → Nonempty (IntegralModels.Model (IntegralModels.row d Y)) → CurveTest.Test u Y) ∧
  (∀ (X : Schemes.Space) [AlgebraicGeometry.Smooth X.hom] (M : X.left.Modules)
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : Connection M),
    WeylKatz.Bundle.Global F → Rational F ∧
      ∀ (N : X.left.Modules) [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
        (G : Connection N), Nonempty (RationalTransport.Factor F G) → RegularSingular G →
        Rational G ∧ DefinableFrames G)

theorem verified : Claims :=
  ⟨fun _ _ _ _ _ _ _ _ => test,fun _ _ _ _ _ F h =>
    ⟨rational F h,fun _ _ _ G ⟨e⟩ hg => factor F G e h hg⟩⟩

end uFinal

end
end SharpPeriods.IntegralTraits
