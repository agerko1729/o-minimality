module

public import PeriodSmoothBase.Smooth
public import PeriodPoint.Matrix
public import PeriodGeneral.System

@[expose] public section

/-! # Square implicit equations for all points of a smooth affine scheme -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle

open SharpLN.LN Boxes Variation Variation.SmoothBase AlgebraicChart

variable {K : Type} [CommRing K] [Algebra ℂ K] {n : ℕ} (Q : Equations K n)
    (t : Fin n → K) {d : Fin n → Derivation ℂ K K} (h : Coordinates t d)

def regular (x : Space (n+Q.a)) := IsUnit (matrix (Q.system t) x)

theorem regular_iff (x : Space (n+Q.a)) :
    regular Q t x ↔ MvPolynomial.eval x (jacobian (Q.system t)).det ≠ 0 := by
  rw [regular,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,RingHom.map_det]
  rfl

def patch : Affine n Q.a where
  eqs := Q.system t
  domain := {x | regular Q t x}
  nonsingular _ hx := hx
  isOpen := by
    simp_rw [regular_iff]
    exact isOpen_ne_fun (continuous_iff_continuousAt.mpr fun x => (eval_analytic _ x).continuousAt) continuous_const

include h in
theorem all_points (x : Space (n+Q.a)) :
    x ∈ (patch Q t).part ↔ ∀ j, val (Q.equation j) x = 0 := by
  have he : evaluate (Q.system t) = Q.map t := rfl
  have hr (i : Fin Q.a) : evaluate (Q.system t) x (Fin.natAdd n i) = val (Q.equation i) x := by
    rw [he]; simp only [Equations.map,Equations.system,Fin.append_right]
  refine ⟨fun hx i => (hr i).symm.trans (hx.2 i),fun hx => ⟨?_,fun i => (hr i).trans (hx i)⟩⟩
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w hv
  apply Q.separates t h x hx
  simpa only [← he,evaluate_derivative] using hv

include h in
theorem closed : IsClosed (patch Q t).part := by
  have he : (patch Q t).part = ⋂ j, {x | val (Q.equation j) x = 0} := by
    ext x; simp only [mem_iInter,mem_ofPred_eq,all_points Q t h]
  rw [he]
  exact isClosed_iInter fun _ =>
    isClosed_eq (continuous_iff_continuousAt.mpr fun x => (poly_analytic _ x).continuousAt) continuous_const

theorem signs : General.Semialgebraic (patch Q t) := by
  apply General.semialgebraic
  simp only [patch,mem_ofPred_eq,regular_iff]
  have hx := Bundle.join_poly (Stokes.Description.Tuple.copy (Volumes.Copy.refl (Descent.size 0 n Q.a)))
  exact ((Bundle.complex_poly hx _).eqv (Cyclic.CP.const 0)).neg

end SharpPeriods.AlgebraicBundle


end

/-! ## Connected algebraic sheets -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle

open SharpLN SharpLN.LN Boxes AlgebraicChart

variable {n a : ℕ} (A : Affine n a)

abbrev Sheet := {B : Set (Space (n+a)) // B ∈ connectedComponentIn A.part '' A.part}

def sheet (x : A.part) : Sheet A := ⟨_,x,x.property,rfl⟩

theorem Sheet.connected (B : Sheet A) : IsConnected B.val := by
  obtain ⟨x,hx,e⟩ := B.property
  rw [← e]
  exact ⟨⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩

theorem Sheet.sub (B : Sheet A) : B.val ⊆ A.part := by
  obtain ⟨x,_,e⟩ := B.property
  rw [← e]
  exact connectedComponentIn_subset _ _

theorem Sheet.eq (B : Sheet A) {z : Space (n+a)} (hz : z ∈ B.val) :
    B.val = connectedComponentIn A.part z := by
  obtain ⟨x,_,e⟩ := B.property
  exact e.symm.trans (connectedComponentIn_eq (e.symm ▸ hz))

theorem Sheet.closed (B : Sheet A) (hA : IsClosed A.part) : IsClosed B.val := by
  obtain ⟨x,h,e⟩ := B.property
  rw [← e,connectedComponentIn_eq_image h]
  exact hA.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

theorem decomposition (hA : General.Semialgebraic A) :
    Finite (Sheet A) ∧ ∀ B : Sheet A, Stokes.Description.Described
      (fun x : RealSpace (Descent.size 0 n a) => Grid.join x ∈ B.val) := by
  obtain ⟨D,hD⟩ := hA
  obtain ⟨s,hn,hd,hs⟩ := Cycles.Tests.budget hD
  obtain ⟨t,ht,hb,hc⟩ := Delineation.cylindrical s ⟨hn,hd⟩
  have hei : Invariant t (Etale.base A 0) := (show Invariant s _ from hs).mono ht
  have step (x y : RealSpace (Descent.size 0 n a)) (hx : Grid.join x ∈ A.part)
      (hy : y ∈ Delineation.region t x) : Grid.join y ∈ connectedComponentIn A.part (Grid.join x) := by
    have h := (hc.connected x).image Grid.join Grid.join_continuous.continuousOn
    refine h.subset_connectedComponentIn ⟨x,Delineation.reg_refl t x,rfl⟩ ?_ ⟨y,hy,rfl⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (hei _ _ hz).mp hx
  constructor
  · let J := range (Delineation.region t)
    let _ : Finite J := regions_finite t
    choose x hx using fun B : Sheet A => (B.connected A).nonempty
    let y (B : Sheet A) := Fin.append (0 : RealSpace 0) (Grid.split (x B))
    let f (B : Sheet A) : J := ⟨_,mem_range_self (y B)⟩
    apply Finite.of_injective f
    intro B C he
    have he' : Delineation.region t (y B) = Delineation.region t (y C) := congrArg Subtype.val he
    have hBC := step (y B) (y C) (by simp only [y,Grid.join_split]; exact B.sub A (hx B))
      (he'.symm ▸ Delineation.reg_refl t (y C))
    simp only [y,Grid.join_split,← B.eq A (hx B)] at hBC
    exact Subtype.ext ((B.eq A hBC).trans (C.eq A (hx C)).symm)
  intro B
  have hp (x y : RealSpace (Descent.size 0 n a)) (hy : y ∈ Delineation.region t x)
      (hx : Grid.join x ∈ B.val) : Grid.join y ∈ B.val := by
    rw [B.eq A hx]
    exact step x y (B.sub A hx) hy
  have hi : Invariant t {x | Grid.join x ∈ B.val} :=
    fun x y hy => ⟨hp x y hy,hp y x (Delineation.reg_symm hy)⟩
  obtain ⟨q,hq,_,_⟩ := hi.formula
  change ∃ d, Volumes.Signs {x | Grid.join x ∈ B.val} d
  rw [← hq]
  exact ⟨_,Volumes.Signs.of_formula q le_rfl (listBound_of_budget q.tests)⟩

variable (hA : IsClosed A.part) (hs : General.Semialgebraic A) (B : Sheet A)

include hs hA in
theorem others_closed : IsClosed (A.part \ B.val) := by
  let _ := (decomposition A hs).1
  have he : A.part \ B.val = ⋃ C : {C : Sheet A // C ≠ B}, C.val.val := by
    ext x; simp only [mem_iUnion,Set.mem_sdiff]
    constructor
    · rintro ⟨hx,hn⟩
      let C := sheet A ⟨x,hx⟩
      have hc : x ∈ C.val := mem_connectedComponentIn hx
      exact ⟨⟨C,fun e => hn (e ▸ hc)⟩,hc⟩
    rintro ⟨⟨C,hC⟩,hx⟩
    exact ⟨C.sub A hx,fun hz => hC (Subtype.ext ((C.eq A hx).trans (B.eq A hz).symm))⟩
  rw [he]
  exact isClosed_iUnion_of_finite (fun C => C.val.closed A hA)

def restrict : Affine n a where
  eqs := A.eqs
  domain := A.domain \ (A.part \ B.val)
  isOpen := A.isOpen.sdiff (others_closed A hA hs B)
  nonsingular x hx := A.nonsingular x hx.1

theorem restrict_eq : (restrict A hA hs B).part = B.val := by
  ext x
  constructor
  · intro hx
    exact not_not.mp fun hn => hx.1.2 ⟨⟨hx.1.1,hx.2⟩,hn⟩
  intro hx
  exact ⟨⟨(B.sub A hx).1,fun h => h.2 hx⟩,(B.sub A hx).2⟩

theorem restrict_signs : General.Semialgebraic (restrict A hA hs B) := by
  unfold General.Semialgebraic Etale.base
  rw [restrict_eq]
  exact (decomposition A hs).2 B

def component : Point.Component (restrict A hA hs B) :=
  Point.connected _ ((restrict_eq A hA hs B).symm ▸ B.connected A)

end SharpPeriods.AlgebraicBundle


end

/-! ## The connection on the field of an irreducible sheet -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle

open SharpLN.LN Boxes Variation Variation.SmoothBase AlgebraicChart
open Horizontal.Principal MvPolynomial

variable {K : Type} [CommRing K] [Algebra ℂ K] {n : ℕ} (Q : Equations K n)
    {t : Fin n → K} {d : Fin n → Derivation ℂ K K} (h : Coordinates t d)
    {A : Affine n Q.a} (ha : A.eqs = Q.system t) (T : Point.Component A)

def poly : CPoly (n+Q.a) →ₐ[ℂ] T.K := { T.pol with commutes' _ := rfl }

include ha in
theorem factors : RingHom.ker Q.morphism.toRingHom ≤ RingHom.ker (poly Q T).toRingHom := by
  rw [← Q.spans,Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  apply (T.zero_iff _).mpr
  simpa only [ha,Equations.system,Fin.append_right] using T.equations i

def into : K →ₐ[ℂ] T.K :=
  AlgHom.liftOfSurjective Q.morphism Q.onto (poly Q T) (factors Q ha T)

theorem into_lift (b : K) : into Q ha T b = T.pol (Q.repr b) := by
  have he : Q.morphism (Q.repr b) = b := Q.affine.lift_eq b
  conv_lhs => rw [← he,into,AlgHom.liftOfSurjective_apply]
  rfl

theorem into_axes (i : Fin n) :
    into Q ha T (t i) = algebraMap (FunctionField n) T.K (Nil.pos i) := by
  rw [into_lift,← T.coordinates.params i,ha,Equations.system,Fin.append_left]
  rfl

theorem constants (i : Fin n) (z : ℂ) : T.D.diff i (algebraMap ℂ T.K z) = 0 := by
  change T.D.diff i (T.coordinates.pol (C z)) = 0
  rw [T.coordinates.constants,T.extension_rule,Nil.diff_const,map_zero]

theorem axes (i j : Fin n) : T.D.diff i (into Q ha T (t j)) = if i=j then 1 else 0 := by
  rw [into_axes,T.extension_rule,Nil.diff_pos]
  split <;> simp

include h in
theorem diff (i : Fin n) (x : K) : T.D.diff i (into Q ha T x) = into Q ha T (d i x) := by
  let g := into Q ha T
  let _ := g.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ K T.K := IsScalarTower.of_algebraMap_eq (fun z => (g.commutes z).symm)
  let D : K →ₗ[ℂ] T.K := {
    toFun := fun a => T.D.diff i (g a)
    map_add' := by intros; simp
    map_smul' := by
      intro z a
      simp only [Algebra.smul_def,map_mul,g.commutes,T.D.product,constants Q T,zero_mul,zero_add,RingHom.id_apply] }
  let E : Derivation ℂ K T.K := Derivation.mk' D (fun a b => by
    change T.D.diff i (g (a*b)) = g a * T.D.diff i (g b) + g b * T.D.diff i (g a)
    rw [map_mul,T.D.product,mul_comm (T.D.diff i _),add_comm])
  let F : Derivation ℂ K T.K := (Algebra.linearMap K T.K).compDer (d i)
  have hf : E = F := h.separates (fun j => by
    change T.D.diff i (into Q ha T (t j)) = g (d i (t j))
    rw [axes,h.dual]
    split <;> simp)
  exact congrArg (fun k : Derivation ℂ K T.K => k x) hf

end SharpPeriods.AlgebraicBundle


end

/-! ## Flatness of the polynomial system given by a local frame -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle

open SharpLN.LN Boxes Variation Variation.SmoothBase AlgebraicChart

variable {K : Type} [CommRing K] [Algebra ℂ K] {n r : ℕ} (Q : Equations K n)
    {t : Fin n → K} {d : Fin n → Derivation ℂ K K} (h : Coordinates t d)
    {A : Affine n Q.a} (ha : A.eqs = Q.system t) (T : Point.Component A)

def fraction (b : K) : Fraction (n+Q.a) := ⟨Q.repr b,1⟩

theorem regular_fraction (b : K) (x) : (fraction Q b).regular x := by
  simp [fraction,Fraction.regular]

theorem value_fraction (b : K) (x) : (fraction Q b).value x = val (Q.repr b) x := by
  simp only [fraction,Fraction.value,map_one,div_one]
  rfl

def equation (A : Affine n Q.a) (Y : Fin n → Matrix (Fin r) (Fin r) K) : Point.Equation A r where
  map i j k := fraction Q (Y i j k)
  regular x _ _ _ _ := regular_fraction Q _ x

variable (Y : Fin n → Matrix (Fin r) (Fin r) K)

theorem evaluated (i j k) : (equation Q A Y).atPoint T i j k = into Q ha T (Y i j k) := by
  simp only [Point.Equation.atPoint,equation,fraction,map_one,div_one,into_lift]

include ha h in
theorem flat (hf : curvature d Y) : T.D.Flat ((equation Q A Y).atPoint T) := by
  intro i j a b
  simp only [Matrix.mul_apply,evaluated Q ha,diff Q h ha]
  simpa only [map_add,map_sum,map_mul] using congrArg (into Q ha T) (hf i j a b)

variable {M : Type} [AddCommGroup M] [Module K M]
    (F : FormalConnection.Flat K M) (e : Module.Basis (Fin r) K M)

include h ha T in
theorem integrable : Descent.Regular A (equation Q A (Variation.matrix F d e)).localMatrix :=
  ((equation Q A _).flat_iff T).mp
    (flat Q h ha T _ ((Variation.basis_system F d e).flat h e.linearIndependent))

end SharpPeriods.AlgebraicBundle
