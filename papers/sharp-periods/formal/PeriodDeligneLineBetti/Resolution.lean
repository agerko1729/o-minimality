module

public import PeriodDeligneLine
public import PeriodMarkedLine.Basic

@[expose] public section

/-! # Relative chains of an embedded pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineBetti
open Topology DeligneLine Cycles.Chains Hyperdescent
variable (S : Diagram.System G)

abbrev inc := S.map 0 1 edge
def dest (i : G.Node) : C(S.X i,S.X 0) :=
  Fin.cases (ContinuousMap.id _) (fun j => (Fin.eq_zero j).symm ▸ inc S) i

theorem project {k} {v : S.Total} (h : v∈S.grade k) : Pair.project S (dest S) k v = v k 0 := by
  change (∑i, mapping (dest S i) k (v k i))=_
  rw [Fin.sum_univ_two,h k 1 (by change k+1≠k;omega),map_zero,add_zero]
  exact mapping_id _

theorem step (x : S.Total) (k : ℕ) :
    S.diff x k 0 = boundary _ k (x (k+1) 0) + mapping (inc S) k (x k 1) := by
  rw [S.diff_apply,Pi.add_apply,S.horiz_apply,S.vert_apply,Fin.sum_univ_two,
    S.edge_zero (i:=0) (j:=0) (by decide),LinearMap.zero_apply,zero_add,S.edge_apply]
  change (1:ℂ) • _ + (∑e:Fin 1,(1:ℂ) • mapping (S.map 0 1 e) k (x k 1))=_
  rw [Fin.sum_univ_one,one_smul,one_smul]

def put (i : G.Node) (k : ℕ) (v : Chain (S.X i) k) : S.Total := fun j =>
  Pi.single i (here k v j)

theorem put_grade (i k v) : put S i k v ∈ S.grade (k+G.level i) := by
  intro j l h
  by_cases a : l=i
  · subst l
    exact (Pi.single_eq_same _ _).trans (here_grade k v j (by omega))
  exact Pi.single_eq_of_ne a _

theorem gets (i k v) : put S i k v k i=v := (Pi.single_eq_same _ _).trans (here_apply _ _)

theorem drops (i k v n j) (h : j≠i) : put S i k v n j=0 := Pi.single_eq_of_ne h _

def pack (k : ℕ) (u : Chain (S.X 0) (k+1)) (v : Chain (S.X 1) k) :=
  put S 0 (k+1) u + put S 1 k v

theorem graded (k u v) : pack S k u v ∈ S.grade (k+1) :=
  Submodule.add_mem _ (put_grade S 0 (k+1) u) (put_grade S 1 k v)

theorem left (k u v) : pack S k u v (k+1) 0=u := by
  rw [pack,Pi.add_apply,Pi.add_apply,gets,drops _ 1 _ _ _ 0 (by decide),add_zero]

theorem right (k u v) : pack S k u v k 1=v := by
  rw [pack,Pi.add_apply,Pi.add_apply,gets,drops _ 0 _ _ _ 1 (by decide),zero_add]

variable (e : IsEmbedding (inc S))

include e in
theorem injective {k} {x y : S.Total} (p : x∈S.cycles k) (q : y∈S.cycles k)
    (h : x k 0=y k 0) : x=y := by
  funext n i
  by_cases a : n+G.level i=k
  · fin_cases i
    · change n=k at a;subst n;exact h
    change n+1=k at a
    subst k
    apply map_injective _ e.injective n
    have g : S.diff x n 0 = S.diff y n 0 := by rw [show S.diff x=0 from p.2,show S.diff y=0 from q.2]
    rw [step,step,h] at g
    exact add_left_cancel g
  exact (p.1 n i a).trans (q.1 n i a).symm

variable (hc : S.Cancel)

include e hc in
theorem pack_cycle (k : ℕ) (u : Chain (S.X 0) (k+1)) (v : Chain (S.X 1) k)
    (h : boundary _ k u + mapping (inc S) k v=0) : pack S k u v∈ S.cycles (k+1) := by
  have p := graded S k u v
  refine ⟨p,injective S e (S.complex hc k ⟨_,p,rfl⟩) (Submodule.zero_mem _) ?_⟩
  rw [step,left,right,h];rfl

include e hc in
theorem resolves (k) : Pair.Resolves S (range (inc S)) (dest S) k := by
  have he (n) := Diagram.embedded_range _ e n
  constructor
  · intro x p
    rw [project S p.1]
    cases k with
    | zero => trivial
    | succ k =>
      change boundary _ k _ ∈ supports (within (range (inc S)) k)
      rw [← he]
      use -x k 1
      have a : S.diff x k 0=0 := by rw [show S.diff x=0 from p.2];rfl
      rw [step] at a
      rw [map_neg];exact (eq_neg_of_add_eq_zero_left a).symm
  · rintro _ ⟨z,hz,rfl⟩
    rw [project S (S.diff_grade hz),step,map_add,residue_boundary,zero_add]
    apply residue_relative
    rw [← he];exact ⟨_,rfl⟩
  · intro x p h
    rw [project S p.1] at h
    obtain ⟨u,hu⟩ := (residue_eq_zero_iff _).mp h
    rw [← he] at hu
    obtain ⟨v,hv⟩ := hu
    refine ⟨pack S k u v,graded S _ _ _,injective S e (S.complex hc k ⟨_,graded S _ _ _,rfl⟩) p ?_⟩
    rw [step,left,right,hv];abel
  intro c
  obtain ⟨u,hu⟩ := representative _ _ c
  cases k with
  | zero =>
    have p : put S 0 0 u∈S.grade 0 := put_grade S 0 0 u
    exact ⟨_,⟨p,S.degree_zero p⟩,by rwa [project S p,gets]⟩
  | succ k =>
    have a : boundary _ k u ∈ supports (within (range (inc S)) k) := hu.isCycle
    rw [← he] at a
    obtain ⟨v,hv⟩ := a
    have p := pack_cycle S e hc k u (-v) (by rw [map_neg,hv,add_neg_cancel])
    exact ⟨_,p,by rwa [project S p.1,left]⟩

end SharpPeriods.DeligneLineBetti


end

/-! ## Complex points of the punctured line -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineBetti
open Topology DeligneLine DeligneKummer AlgebraicBundleSheet
open scoped AffineRings
variable {n m : ℕ} (P : Poles ℂ n)

def atPoint (x : MarkedLine.Line P.a) : Pt P.Ring :=
  P.at' x.val (fun i => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (x.prop i)))

theorem poly_at (x : MarkedLine.Line P.a) (q : Polynomial ℂ) :
    atPoint P x (P.lift q)=q.eval x.val := P.at_poly _ _ _

theorem at_t (x : MarkedLine.Line P.a) : atPoint P x P.t=x.val :=
  (poly_at P x Polynomial.X).trans Polynomial.eval_X

theorem nonzero (x : Pt P.Ring) (i) : x P.t ≠ P.a i := by
  have e := ((P.unit i).map x).ne_zero
  rw [Poles.g,map_sub,AlgHom.commutes] at e
  exact sub_ne_zero.mp e

def coord (x : Pt P.Ring) : MarkedLine.Line P.a := ⟨x P.t,nonzero P x⟩

theorem at_poly (x : Pt P.Ring) (q : Polynomial ℂ) : x (P.lift q)=q.eval (x P.t) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add,map_add,ha,hb,Polynomial.eval_add]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,P.constant,map_mul,
      map_pow,AlgHom.commutes,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    rfl

theorem inverse (x : Pt P.Ring) : atPoint P (coord P x)=x := by
  apply AlgHom.ext
  intro a
  obtain ⟨k,q,e⟩ := IsLocalization.Away.surj P.den a
  let y := atPoint P (coord P x)
  have g (b) : y (P.lift b)=x (P.lift b) := (poly_at _ _ _).trans (at_poly P x b).symm
  have u : IsUnit (P.lift P.den) := IsLocalization.Away.algebraMap_isUnit P.den
  apply ((u.map x).pow k).mul_right_cancel
  change y a * (x (P.lift P.den))^k = x a * (x (P.lift P.den))^k
  conv_lhs => rw [← g,← map_pow,← map_mul,e]
  rw [← map_pow,← map_mul,e,g]

theorem continuous_atPoint : Continuous (atPoint P) := by
  apply (AffineRings.continuous_iff _).mpr
  intro a
  obtain ⟨k,q,e⟩ := IsLocalization.Away.surj P.den a
  have u (x : MarkedLine.Line P.a) : P.den.eval x.val^k ≠ 0 := by
    rw [← poly_at]
    exact (((IsLocalization.Away.algebraMap_isUnit P.den).map (atPoint P x)).pow k).ne_zero
  have h (x : MarkedLine.Line P.a) : atPoint P x a=q.eval x.val/P.den.eval x.val^k := by
    apply (eq_div_iff (u x)).mpr
    rw [← poly_at,← map_pow,← map_mul,e,poly_at]
  simp_rw [h]
  exact (q.continuous.comp continuous_subtype_val).div
    ((P.den.continuous.comp continuous_subtype_val).pow k) u

def homeo : Pt P.Ring ≃ₜ MarkedLine.Line P.a where
  toFun := coord P
  invFun := atPoint P
  left_inv := inverse P
  right_inv x := Subtype.ext (at_t P x)
  continuous_toFun := (AffineRings.continuous_eval P.t).subtype_mk _
  continuous_invFun := continuous_atPoint P

end SharpPeriods.DeligneLineBetti


end

/-! ## The genuine topological pair of the marks -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLineBetti
open Topology DeligneLine DeligneKummer AlgebraicBundleSheet
open scoped AffineRings
variable {n m : ℕ} (P : Poles ℂ n)

variable {P} (M : Marks P m)

theorem distinct : MarkedLine.Distinct P.a M.b where
  poles i j h := Classical.byContradiction fun e => (P.distinct i j e).ne_zero (sub_eq_zero.mpr h)
  marks i j h := Classical.byContradiction fun e => (M.distinct i j e).ne_zero (sub_eq_zero.mpr h)
  avoids j i := sub_ne_zero.mp (M.avoids i j).ne_zero

def index (j : Fin (m+1)) : Pt (Marks.Ring ℂ m) := Pi.evalAlgHom ℂ _ j

theorem indices : Surjective (index (m:=m)) := by
  intro x
  obtain ⟨j,h⟩ : ∃j:Fin (m+1),x (Pi.single j 1)≠0 := by
    by_contra! a
    have e := congrArg x (Finset.univ_sum_single (1 : Marks.Ring ℂ m))
    simp only [map_sum,Pi.one_apply,a,Finset.sum_const_zero,map_one] at e
    exact zero_ne_one e
  refine ⟨j,AlgHom.ext fun a => mul_left_cancel₀ h ?_⟩
  change x (Pi.single j 1) * a j = x (Pi.single j 1) * x a
  have e : x (algebraMap ℂ (Marks.Ring ℂ m) (a j))=a j := x.commutes _
  rw [← e,← map_mul,← map_mul,multiply,multiply]
  rfl

theorem included (j) :
    homeo P (inc (D M).space (index j)) = (distinct M).mark j :=
  Subtype.ext (M.at_t j)

theorem embedding : IsEmbedding (inc (D M).space) := by
  have : Finite (Pt (Marks.Ring ℂ m)) := Finite.of_surjective _ indices
  let u := inc (D M).space
  have e : Injective u := by
    intro x y h
    apply AlgHom.ext;intro b
    obtain ⟨a,rfl⟩ := M.onto b
    exact DFunLike.congr_fun h a
  have : CompactSpace ((D M).space.X 1) := (inferInstance : CompactSpace (Pt (Marks.Ring ℂ m)))
  have : T2Space ((D M).space.X 0) := (homeo P).isEmbedding.t2Space
  exact (u.continuous.isClosedEmbedding e).isEmbedding

theorem corresponds (x : Pt P.Ring) :
    x ∈ range (inc (D M).space) ↔ homeo P x∈MarkedLine.marks P.a M.b := by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨j,rfl⟩ := indices y
    rw [included]
    exact (distinct M).member _
  rintro ⟨j,h⟩
  refine ⟨index j,(homeo P).injective ?_⟩
  rw [included];exact Subtype.ext h.symm

def target (i : G.Node) : C((D M).space.X i,MarkedLine.Line P.a) :=
  (⟨homeo P,(homeo P).continuous⟩ : C(Pt P.Ring,MarkedLine.Line P.a)).comp (dest (D M).space i)

theorem resolution (k) :
    Hyperdescent.Pair.Resolves (X:=TopCat.of (MarkedLine.Line P.a)) (D M).space (MarkedLine.marks P.a M.b) (target M) k :=
  (resolves _ (embedding M) (D M).square k).retarget (Y:=TopCat.of (MarkedLine.Line P.a))
    (Cycles.Transport.ofHomeomorph (Y:=TopCat.of (MarkedLine.Line P.a)) (homeo P) (corresponds M)) (target M) (fun _ _ => rfl)

end SharpPeriods.DeligneLineBetti
