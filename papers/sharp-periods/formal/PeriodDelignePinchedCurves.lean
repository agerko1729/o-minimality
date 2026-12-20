module

public import PeriodDeligneNormalizedLine

@[expose] public section

/-! # Subalgebras containing the ideal of a finite reduced marking -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePinchedCurves
open DeligneLineBetti DeligneKummer DeligneNormalization DeligneNormalizedLine
open scoped AffineRings Schemes
variable {n m : ℕ} {P : Poles ℂ n} (M : Marks P m)

def factors := ∏i, (Polynomial.X-Polynomial.C (M.b i))
def cut := P.lift (factors M)

theorem nonzero : cut M≠0 := by
  unfold cut
  rw [← map_zero P.lift]
  exact P.injective.ne (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)

theorem roots (x : MarkedLine.Line P.a) :
    atPoint P x (cut M)=0 ↔ x∈MarkedLine.marks P.a M.b := by
  rw [cut,poly_at,factors,Polynomial.eval_prod,Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ,true_and,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    sub_eq_zero]
  rfl

theorem point_eq (i : Fin (m+1)) : atPoint P ((distinct M).mark i)=M.at' i := rfl

theorem vanishes : M.eval (cut M)=0 :=
  funext fun i => (roots M ((distinct M).mark i)).mpr ((distinct M).member i)

variable (R : Subalgebra ℂ P.Ring)

def Contains := ∀x,M.eval x=0 → x∈R
def ideal : Ideal R := RingHom.ker (M.eval.comp R.val)
abbrev inclusion := R.val
variable (h : Contains M R)

include h in
theorem conductor : ideal M R ≤ DeligneNormalization.conductor R.val := by
  intro r hr x
  change M.eval r.val=0 at hr
  have e : M.eval (r.val*x)=0 := by rw [map_mul,hr,zero_mul]
  exact ⟨⟨_,h _ e⟩,rfl⟩

include h in
theorem finite : Module.Finite R P.Ring := by
  let f := fun j => P.lift (M.term j)
  let Q := Submodule.span R (insert 1 (range f))
  have e (x : P.Ring) : P.lift (M.interpolation (M.eval x))∈Q := by
    rw [Marks.interpolation,map_sum]
    apply Q.sum_mem
    intro i _
    rw [map_mul,P.constant]
    exact Q.smul_mem (algebraMap ℂ R (M.eval x i))
      (Submodule.subset_span (mem_insert_of_mem _ (mem_range_self i)))
  have t : Q=⊤ := by
    apply top_unique
    intro x _
    let v := P.lift (M.interpolation (M.eval x))
    have hv : x-v∈R := h _ (by rw [map_sub,M.interpolates,sub_self])
    let w : R := ⟨x-v,hv⟩
    have g := Q.smul_mem w (Submodule.subset_span (mem_insert _ _))
    change (x-v)*1∈Q at g
    rw [mul_one] at g
    exact (sub_add_cancel x v) ▸ Q.add_mem g (e x)
  exact ⟨t ▸ Submodule.fg_span ((finite_range f).insert 1)⟩

def witness : R := ⟨cut M,h _ (vanishes M)⟩
theorem selected : witness M R h∈ideal M R := vanishes M

include h in
theorem normalizes : Normalizes R.val := by
  refine ⟨Subtype.val_injective,RingHom.finite_algebraMap.mpr (finite M R h),fun x => ?_⟩
  let a := witness M R h
  obtain ⟨b,hb⟩ := conductor M R h (selected M R h) x
  exact ⟨a,b,fun e => nonzero M (congrArg Subtype.val e),hb.symm⟩

end SharpPeriods.DelignePinchedCurves


end

/-! ## Arbitrary identifications of the marked points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePinchedCurves
open DeligneLineBetti DeligneKummer DeligneNormalization DeligneNormalizedLine
open scoped AffineRings Schemes
variable {n m : ℕ} {P : Poles ℂ n} (M : Marks P m)

def model (R : Subalgebra ℂ P.Ring) (h : Contains M R) : Model (ideal M R) where
  n := n
  m := m
  poles := P
  marks := M
  f := R.val
  birational := normalizes M R h
  covers := fun _ v _ t => v (conductor M R h t)
  support x := by
    constructor
    · exact fun e => (roots M x).mp (e (selected M R h))
    rintro ⟨j,hj⟩ z hz
    have e : x=(distinct M).mark j := Subtype.ext hj
    change atPoint P x z.val=0
    rw [e,point_eq]
    exact congrFun hz j

variable {ι : Type} (p : Fin (m+1) → ι)

def same : Subalgebra ℂ P.Ring :=
  ⨅i,⨅j,⨅_:p i=p j,AlgHom.equalizer (M.at' i) (M.at' j)

theorem mem (v : P.Ring) : v∈same M p ↔ ∀i j,p i=p j → M.eval v i=M.eval v j := by
  simp only [same,Algebra.mem_iInf];rfl

theorem contains : Contains M (same M p) :=
  fun v e => (mem M p v).mpr (fun i j _ => by rw [e];rfl)

def pinched := model M _ (contains M p)

abbrev char (j : Fin (m+1)) := (M.at' j).comp (same M p).val

theorem equal (i j) : char M p i=char M p j ↔ p i=p j := by
  refine ⟨fun e => ?_,fun q => AlgHom.ext fun v => (mem M p v.val).mp v.prop i j q⟩
  let u : Marks.Ring ℂ m := fun k => if p i=p k then 1 else 0
  obtain ⟨v,hv⟩ := M.onto u
  have t : v∈same M p := (mem M p v).mpr fun s r q => by rw [hv];simp only [u,q]
  have g := DFunLike.congr_fun e (⟨v,t⟩ : same M p)
  change M.eval v i=M.eval v j at g
  rw [hv] at g
  by_contra q
  simp [u,q] at g

theorem nonnormal (q : ¬Injective p) : ¬IsIntegrallyClosed (same M p) := by
  intro h
  let _ := h
  let _ := domain P
  obtain ⟨t,ht⟩ := invertible _ (normalizes M _ (contains M p)) P.t
  apply q
  intro i j eq
  apply (distinct M).marks
  rw [← M.at_t,← M.at_t,← ht]
  exact (mem M p _).mp t.prop i j eq

end SharpPeriods.DelignePinchedCurves


end

/-! ## A tangent obstruction at a multiple point -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePinchedCurves
open DeligneLineBetti DeligneKummer DeligneNormalization DeligneNormalizedLine
open scoped AffineRings Schemes
variable {n m : ℕ} {P : Poles ℂ n} (M : Marks P m)

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
  (f : R →ₐ[ℂ] S) (d : Derivation ℂ S S) (a b : S →ₐ[ℂ] ℂ)

theorem lift [Algebra.FormallySmooth ℂ R] :
    ∃D:Derivation ℂ R R,∀x,a (f (D x))=a (d (f x)) := by
  let g := a.comp f
  let _ := g.toRingHom.toAlgebra
  have : IsScalarTower ℂ R ℂ := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  let y : R →ₗ[R] ℂ := Algebra.linearMap R ℂ
  let v : Derivation ℂ R ℂ :=
    { toLinearMap := a.toLinearMap.comp (d.toLinearMap.comp f.toLinearMap)
      map_one_eq_zero' := by change a (d (f 1))=0;rw [map_one,d.map_one_eq_zero,map_zero]
      leibniz' := fun x z => by
        change a (d (f (x*z)))=_
        rw [map_mul,d.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]
        rfl }
  have hy : Surjective y := fun z => ⟨algebraMap ℂ R z,g.commutes z⟩
  obtain ⟨u,hu⟩ := Module.projective_lifting_property y v.liftKaehlerDifferential hy
  use u.compDer (KaehlerDifferential.D ℂ R)
  intro x
  exact (DFunLike.congr_fun hu ((KaehlerDifferential.D ℂ R) x)).trans (v.liftKaehlerDifferential_comp_D x)

theorem obstructed (eq : a.comp f=b.comp f) (x y z : R) (rel : x*y=z*z*z)
    (hx : b (f x)=0) (hy : b (f y)=0) (hz : b (f z)=0)
    (a' : a (d (f x))≠0) (b' : b (d (f y))≠0) (bx : b (d (f x))=0) :
    ¬Algebra.FormallySmooth ℂ R := by
  intro h
  let _ := h
  obtain ⟨D,t⟩ := lift f d a
  have e : b (f (D x))=a (d (f x)) := (DFunLike.congr_fun eq _).symm.trans (t x)
  have q := congrArg (fun r => b (d (f (D r)))) rel
  simp only [D.leibniz,smul_eq_mul,map_add,map_mul,d.leibniz,hx,hy,hz,bx,
    zero_mul,mul_zero,add_zero,zero_add,e] at q
  exact mul_ne_zero a' b' q

end SharpPeriods.DelignePinchedCurves


end

/-! ## Pinching two distinct points produces a genuine singularity -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePinchedCurves
open DeligneLineBetti DeligneKummer DeligneNormalization DeligneNormalizedLine
open scoped AffineRings Schemes
variable {n m : ℕ} {P : Poles ℂ n} (M : Marks P m)

def left (i) := P.t-P.c (M.b i)
def right (i) := P.lift (M.product i)

theorem product (i) : left M i * right M i = cut M := by
  unfold left right cut factors Marks.product
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),map_mul,map_sub,P.constant]
  rfl

theorem at_cut (j) : M.at' j (cut M)=0 := congrFun (vanishes M) j
theorem at_left (j i) : M.at' j (left M i)=M.b j-M.b i := by
  rw [left,map_sub,AlgHom.commutes];exact congrArg (· - M.b i) (M.at_t j)
theorem at_right (j) : M.at' j (right M j)≠0 := by
  change M.eval (P.lift (M.product j)) j≠0
  rw [M.at_poly];exact (M.unit j).ne_zero

theorem derivative (j) : M.at' j (P.dx (cut M))≠0 := by
  have e : P.dx (left M j)=1 := by
    rw [left,map_sub,P.dx_t,Derivation.map_algebraMap,sub_zero]
  rw [← product M j,P.dx.leibniz,smul_eq_mul,smul_eq_mul,e,mul_one,map_add,map_mul,
    at_left,sub_self,zero_mul,zero_add]
  exact at_right M j

theorem times (j) (r:P.Ring) : M.at' j (P.dx (cut M*r))=M.at' j r*M.at' j (P.dx (cut M)) := by
  rw [P.dx.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,at_cut,zero_mul,zero_add,map_mul]

variable {ι : Type} (p : Fin (m+1) → ι)
def mul (r : P.Ring) : same M p :=
  ⟨cut M*r,contains M p _ (by rw [map_mul,vanishes,zero_mul])⟩

theorem singular {i j : Fin (m+1)} (d : i≠j) (e : p i=p j) :
    ¬Algebra.FormallySmooth ℂ (same M p) := by
  let x := mul M p (left M j)
  let y := mul M p (right M j)
  let z := witness M (same M p) (contains M p)
  have h : x*y=z*z*z := by
    apply Subtype.ext
    change (cut M*left M j)*(cut M*right M j)=cut M*cut M*cut M
    rw [mul_mul_mul_comm,product]
  have a (v : P.Ring) : M.at' j (cut M*v)=0 := by rw [map_mul,at_cut,zero_mul]
  have b : M.at' i (P.dx (cut M*left M j))≠0 := by
    rw [times,at_left];exact mul_ne_zero (M.distinct i j d).ne_zero (derivative M i)
  have c : M.at' j (P.dx (cut M*right M j))≠0 := by
    rw [times];exact mul_ne_zero (at_right M j) (derivative M j)
  have f : M.at' j (P.dx (cut M*left M j))=0 := by rw [times,at_left,sub_self,zero_mul]
  exact obstructed (same M p).val P.dx (M.at' i) (M.at' j) ((equal M p i j).mpr e)
    x y z h (a _) (a _) (at_cut M j) b c f

end SharpPeriods.DelignePinchedCurves


end

/-! ## A nonsplit mixed extension on an actual singular scheme -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePinchedCurves
open DeligneLineBetti DeligneKummer DeligneNormalization DeligneNormalizedLine
open scoped AffineRings Schemes
variable {n m : ℕ} {P : Poles ℂ n} (M : Marks P m)

def two := DeligneLineHodge.marks (DeligneLineExtension.kummer 2 (by norm_num) (by norm_num))
def glued := pinched two (fun _ => ())
abbrev Ring := same two (fun _ => ())

theorem bad : ¬Algebra.FormallySmooth ℂ Ring := singular two _ (by decide : (0:Fin 2)≠1) rfl
theorem mixed :
    ¬ RationalHodge.Rational (RelativeBetti.lattice (DeligneNormalizedLine.pair (ideal two Ring)) 1)
      (glued.mixed.F 1) := by
  intro t
  exact DeligneLineExtension.two ((DeligneLineExtension.split _).mpr (glued.split.mp t))

structure Claims : Prop where
  identified : ∀ {n m : ℕ} {P : Poles ℂ n} (M : Marks P m) {ι : Type} (p : Fin (m+1) → ι)
    (i j : Fin (m+1)),char M p i=char M p j ↔ p i=p j
  rational : ∀ {n m : ℕ} {P : Poles ℂ n} (M : Marks P m) {ι : Type} (p : Fin (m+1) → ι),
    Algebra.FiniteType ℂ (same M p) ∧ DeligneTate.graded (pinched M p).mixed ∧
      (∀i j,i≠j → p i=p j → ¬Algebra.FormallySmooth ℂ (same M p))
  example' : ¬Algebra.FormallySmooth ℂ Ring ∧
    ¬ RationalHodge.Rational (RelativeBetti.lattice (DeligneNormalizedLine.pair (ideal two Ring)) 1)
      (glued.mixed.F 1)

theorem verified : Claims := by
  refine ⟨@equal,?_,⟨bad,mixed⟩⟩
  intro _ _ P M _ p
  let _ := P.smooth
  exact ⟨finiteType _ (normalizes M _ (contains M p)),(pinched M p).graded,fun _ _ => singular M p⟩

end SharpPeriods.DelignePinchedCurves
