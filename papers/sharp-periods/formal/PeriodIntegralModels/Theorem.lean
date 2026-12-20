module

public import PeriodAffineRings.AffineMaps
public import PeriodDescent.Realization
public import PeriodIntegralModels.Global
public import PeriodRationalSections.Horizontal
public import PeriodWeylKatz.Bundle

@[expose] public section

/-!
# Arithmetic divisibility on the full étale chart
-/

namespace SharpPeriods.IntegralModels

open Set Function Filter Arithmetic

set_option autoImplicit false

noncomputable section

/-!
## Integral models stable under finitely many affine derivations
-/

section iStable

open scoped Classical
open SharpPeriods.Lattice
variable {R : Type} [CommRing R] [Algebra ℂ R] {n r : ℕ}

def operator (d : Derivation ℂ R R) : RingDerivative R :=
  ⟨d.toLinearMap.toAddMonoidHom,fun x y => by
    change d (x*y) = d x * y + x * d y
    rw [d.leibniz,smul_eq_mul,smul_eq_mul];ring⟩

def row (d : Fin n → Derivation ℂ R R) (Y : Fin n → Matrix (Fin r) (Fin r) R) (i : Fin n) :
    RowEquation R r := ⟨operator (d i),Y i⟩

variable (d : Fin n → Derivation ℂ R R) (Y : Fin n → Matrix (Fin r) (Fin r) R)

theorem stable [Algebra.FiniteType ℂ R] {s : Set R} (hs : s.Finite) :
    ∃ A : Subring R, Generated A ∧ s ⊆ A ∧ ∀ i, (row d Y i).Closed A := by
  let E := AffineRings.affine R
  let v := s ∪ range (fun p : Fin n × Fin E.number => d p.1 (E.gen p.2)) ∪
    range (fun p : Fin n × Fin r × Fin r => Y p.1 p.2.1 p.2.2)
  have hv : v.Finite := (hs.union (finite_range _)).union (finite_range _)
  obtain ⟨B,hB,hpoly⟩ := choose_coefficients (E.lift '' v) (hv.image _)
  let f := (algebraMap ℂ R).comp B.subtype
  obtain ⟨c,hc,he⟩ := hB.self
  let a := range E.gen ∪ f '' c
  let A := Subring.closure a
  have hx (i) : E.gen i ∈ A := Subring.subset_closure (.inl (mem_range_self _))
  have ha : ⊤ ≤ A.comap f := by
    rw [← he,Subring.closure_le]
    exact fun y hy => Subring.subset_closure (.inr ⟨y,hy,rfl⟩)
  have hm : v ⊆ A := by
    intro x h
    obtain ⟨p,hp⟩ := hpoly _ ⟨x,h,rfl⟩
    let g := E.π.toRingHom.comp (MvPolynomial.map B.subtype)
    have ht : g p = x := by change E.π (MvPolynomial.map B.subtype p) = x; rw [hp,E.lift_eq]
    rw [← ht]
    refine eval_inside g A (fun b => ?_) (fun j => ?_) p
    · change E.π (MvPolynomial.map B.subtype (MvPolynomial.C b)) ∈ A
      rw [MvPolynomial.map_C,← MvPolynomial.algebraMap_eq,E.π.commutes]
      exact ha (show b ∈ ⊤ from trivial)
    change E.π (MvPolynomial.map B.subtype (MvPolynomial.X j)) ∈ A
    rw [MvPolynomial.map_X]
    exact hx j
  refine ⟨A,Generated.of_finite ((finite_range _).union (hc.image _)),fun _ h => hm (.inl (.inl h)),
    fun i => ⟨?_,fun j k => hm (.inr ⟨(i,j,k),rfl⟩)⟩⟩
  apply RingDerivative.closure_stable
  rintro _ (⟨j,rfl⟩ | ⟨b,_,rfl⟩)
  · exact hm (.inl (.inr ⟨(i,j),rfl⟩))
  change d i (algebraMap ℂ R b.val) ∈ A
  rw [Derivation.map_algebraMap]
  exact A.zero_mem

end iStable

/-!
## Arithmetic coordinate rows in a differential field
-/

section iField

open RowEquation SharpPeriods.Lattice
variable {K ι M : Type} [Field K] [AddCommGroup M] [Module K M] {r : ℕ}
  {D : Calculus K ι} (B : Descent.Connection D M) (E : Descent.Basis K M r)

theorem field (h : B.Arithmetic E) (i : ι) : Global (ofField D (B.matrix E) i) := by
  obtain ⟨S,hs,he⟩ := h
  refine ⟨S,hs,?_⟩
  filter_upwards [he] with p hp hpr
  obtain ⟨k,hk⟩ := hp hpr i
  refine ⟨k,fun a b => ?_⟩
  obtain ⟨z,hz,hv⟩ := hk a b
  rw [B.iterate,Descent.vec,E.apply_symm_apply] at hv
  refine ⟨z,hz,?_⟩
  rw [Module.End.pow_apply]
  exact hv

end iField

/-!
## The generic points of an affine chart jointly detect global nilpotence
-/

section iChart

open scoped Classical Topology Schemes AlgebraicGeometry
variable {X : Schemes.Space} {M : X.left.Modules}

open AlgebraicBundle RowEquation
variable (C : Chart M) (F : Connection M)

def embedding (s : C.Pieces) := (C.into s).toRingHom

theorem separate : Injective (diag (embedding C)) := by
  intro a b h
  apply RationalSections.coordinate_ext C.coordinates
  intro x
  let p := Op.point C.U x
  have hp : p ∈ Op.locus C.U := Op.mem C.U x
  let s := C.chosen p hp
  let T := C.generic s
  have ht : C.loc p ∈ (C.part s).part := C.inside_chosen p hp
  have he : T.pol (C.Q.repr a) = T.pol (C.Q.repr b) := by
    have hh := congrFun h s
    change C.into s a = C.into s b at hh
    simpa only [Chart.into,into_lift] using hh
  have hv : Variation.SmoothBase.val (C.Q.repr a) (C.loc p) = Variation.SmoothBase.val (C.Q.repr b) (C.loc p) :=
    Descent.Eval.equal (T.root ht) (Descent.Eval.poly _) (he.symm ▸ Descent.Eval.poly _)
  rw [C.loc_value hp,C.loc_value hp,Op.value_eq _ _ hp,Op.value_eq _ _ hp,Op.char_point] at hv
  exact hv

def generic (s : C.Pieces) (i : Fin C.n) :=
  ofField (C.generic s).D ((C.system F s).atPoint (C.generic s)) i

theorem embedding_maps (s : C.Pieces) (i : Fin C.n) :
    (row C.d (C.matrix F) i).Maps (generic C F s i) (embedding C s) :=
  ⟨fun x => (AlgebraicBundle.diff C.Q C.coordinates rfl (C.generic s) i x).symm,
    fun a b => (evaluated C.Q rfl (C.generic s) (C.matrix F) i a b).symm⟩

variable [AlgebraicGeometry.Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem generic_global (h : WeylKatz.Bundle.Global F) (s : C.Pieces) (i : Fin C.n) :
    Global (generic C F s i) := by
  let T := C.generic s
  let E := ((C.origin s).basis C (C.center s)).equivFun
  have he := (h C s).arithmetic T.frame T.extension_rule E
  unfold generic
  rw [← C.matrix_differential F s]
  exact field _ E he i

theorem chart_global (h : WeylKatz.Bundle.Global F) (i : Fin C.n) : Global (row C.d (C.matrix F) i) := by
  let _ := Fintype.ofFinite C.Pieces
  obtain ⟨A,ha,_,hc⟩ := stable C.d (C.matrix F) (s := ∅) finite_empty
  exact recover (embedding C) _ _ ha (hc i) (separate C) (fun s => embedding_maps C F s i)
    (fun s => generic_global C F h s i)

end iChart

/-!
## A common stable model for commuting covariant derivatives
-/

section iComm

open scoped Classical Topology Schemes AlgebraicGeometry
variable {X : Schemes.Space} {M : X.left.Modules}

open AlgebraicBundle RowEquation
variable (C : Chart M) (F : Connection M)

theorem commuting (i j : Fin C.n) : Function.Commute (row C.d (C.matrix F) i).op (row C.d (C.matrix F) j).op := by
  intro x
  funext a
  apply separate C
  funext s
  let f := embedding C s
  let X := row C.d (C.matrix F)
  let Y := generic C F s
  have h (k v) : send f ((X k).op v) = (Y k).op (send f v) := (embedding_maps C F s k).action v
  have he : send f ((X i).op ((X j).op x)) = send f ((X j).op ((X i).op x)) := by
    rw [h,h,h,h]
    let T := C.generic s
    have hg := (C.system F s).flat_iff T |>.mpr (C.regular F s)
    exact T.D.flat_commutes _ T.commutes hg _ _ _
  exact congrFun he a

variable {R : Type} [CommRing R] {ι : Type} {r : ℕ} (Y : ι → RowEquation R r)

def Commuting := ∀ i j, Function.Commute (Y i).op (Y j).op

structure Model where
  A : Subring R
  fg : Generated A
  closed : ∀ i, (Y i).Closed A
  commute : Commuting Y
  kills : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ i, ∃ k, ((Y i).restrict (closed i)).Kills p (p*k)

variable {Y}

def Model.rows (Q : Model Y) (i : ι) := (Y i).restrict (Q.closed i)

theorem Model.commutes (Q : Model Y) : Commuting Q.rows := by
  intro i j x
  have he (k v) : send Q.A.subtype ((Q.rows k).op v) = (Y k).op (send Q.A.subtype v) :=
    ((Y k).inclusion (Q.closed k)).action _
  have h : send Q.A.subtype ((Q.rows i).op ((Q.rows j).op x)) = send Q.A.subtype ((Q.rows j).op ((Q.rows i).op x)) := by
    rw [he,he,he,he]; exact Q.commute ..
  exact funext fun a => Subtype.ext (congrFun h a)

theorem model [Algebra ℂ R] [Algebra.FiniteType ℂ R] {n : ℕ}
    {d : Fin n → Derivation ℂ R R} {B : Fin n → Matrix (Fin r) (Fin r) R}
    (hc : Commuting (row d B)) (hg : ∀ i, Global (row d B i)) {s : Set R} (hs : s.Finite) :
    ∃ Q : Model (row d B), s ⊆ Q.A := by
  obtain ⟨A,ha,he,h⟩ := stable d B hs
  refine ⟨⟨A,ha,h,hc,?_⟩,he⟩
  filter_upwards [eventually_all.mpr (fun i => (hg i).any ha (h i))] with p hp hpr i
  obtain ⟨k,hk⟩ := hp i hpr
  exact ⟨k,(kills_iff (h i)).mpr hk⟩

variable [AlgebraicGeometry.Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem chart (h : WeylKatz.Bundle.Global F) {s : Set C.ring} (hs : s.Finite) :
    ∃ Q : Model (row C.d (C.matrix F)), s ⊆ Q.A := model (commuting C F) (chart_global C F h) hs

end iComm

/-!
## Arithmetic divisibility on the full étale chart
-/

section iFinal

open scoped AlgebraicGeometry
open AlgebraicBundle
def Claims : Prop :=
  (∀ (R : Type) [CommRing R] (A B : Subring R), Generated A → Generated B →
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ r ∈ B, (p:R)*r ∈ A → r ∈ A) ∧
  (∀ (X : Schemes.Space) [AlgebraicGeometry.Smooth X.hom] (M : X.left.Modules)
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    (F : Connection M), WeylKatz.Bundle.Global F → ∀ (C : Chart M) (s : Set C.ring), s.Finite →
      ∃ Q : Model (row C.d (C.matrix F)), s ⊆ Q.A)

theorem verified : Claims :=
  ⟨fun _ _ _ _ ha hb => saturation ha hb,fun _ _ _ _ _ F h C _ hs => chart C F h hs⟩

end iFinal

end
end SharpPeriods.IntegralModels
