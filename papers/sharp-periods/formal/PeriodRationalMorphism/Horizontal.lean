module

public import PeriodRationalMorphism.Inverse

@[expose] public section

/-!
# A local fundamental solution matrix differentiates the intertwiner
-/

namespace SharpPeriods.RationalMorphism

open Set Function Filter AlgebraicBundle RationalEtale RationalTransport

set_option autoImplicit false

noncomputable section

/-!
## A morphism of solution spaces in simultaneous frames
-/

section mLinear

open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
variable (P : Patch M N) (e : Family M N)
  {F : Connection M} {G : Connection N}

def matrix (x : Pt P.C.ring) : Matrix (Fin P.D.r) (Fin P.C.r) ℂ :=
  let y := Op.point P.C.U x
  let h := Op.mem P.C.U x
  LinearMap.toMatrix' ((P.D.linear y h).toLinearMap.comp ((e y).comp (P.C.linear y h).symm.toLinearMap))

theorem output (x : Pt P.C.ring) (w : Dual M (Op.point P.C.U x)) :
    (matrix P e x).mulVec (P.C.vector _ w) = P.D.vector _ (e _ w) := by
  rw [matrix,LinearMap.toMatrix'_mulVec]
  change P.D.linear _ (Op.mem P.C.U x) (e _ ((P.C.linear _ (Op.mem _ x)).symm (P.C.linear _ (Op.mem _ x) w))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

abbrev Index := Fin P.D.r × Fin P.C.r

def entry (j : Index P) (x : Pt P.C.ring) : ℂ := matrix P e x j.1 j.2

def target (G : Connection N) : Fin P.C.n → Matrix (Fin P.D.r) (Fin P.D.r) P.C.ring := P.D.matrix G

def connection (F : Connection M) (G : Connection N) (i : Fin P.C.n) (j k : Index P) : P.C.ring :=
  (if k.2 = j.2 then target P G i j.1 k.1 else 0) -
    (if k.1 = j.1 then P.C.matrix F i k.2 j.2 else 0)

theorem apply_connection {R : Type} [CommRing R] (x : P.C.ring →+* R)
    (F : Connection M) (G : Connection N) (i) (j : Index P) (w : Index P → R) :
    ∑ k, x (connection P F G i j k) * w k =
      (∑ l, x (target P G i j.1 l) * w (l,j.2)) -
        ∑ k, x (P.C.matrix F i k j.2) * w (j.1,k) := by
  simp only [connection,map_sub,sub_mul,Finset.sum_sub_distrib,Fintype.sum_prod_type]
  rw [Finset.sum_comm (f := fun a b => x (if a = j.1 then P.C.matrix F i b j.2 else 0) * w (a,b))]
  simp only [apply_ite x,map_zero,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end mLinear

/-!
## Differentiation of matrix equations in inverse coordinates
-/

section mProduct

open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
variable (C : Chart M) {x : Pt C.ring} (u : RationalSections.Local C.t x) (i : Fin C.n)
  {r : ℕ} (f g : Fin r → Pt C.ring → ℂ)
  (hf : ∀ j, AnalyticAt ℂ (f j ∘ u.g) (coords C.t x))
  (hg : ∀ j, AnalyticAt ℂ (g j ∘ u.g) (coords C.t x))

include hf hg in
theorem product :
    u.slope i (fun y => ∑ j, f j y * g j y) =
      (∑ j, f j x * u.slope i (g j)) + ∑ j, g j x * u.slope i (f j) := by
  have he (j) := u.mul i (hf j).differentiableAt (hg j).differentiableAt
  rw [← Finset.sum_add_distrib]
  refine Eq.trans ?_ (Finset.sum_congr rfl (fun j _ => he j))
  have h := fderiv_fun_sum (fun j (_ : j ∈ Finset.univ) => ((hf j).mul (hg j)).differentiableAt)
  exact (DFunLike.congr_fun h (Pi.single i 1)).trans (sum_apply ..)

end mProduct

/-!
## A local fundamental solution matrix differentiates the intertwiner
-/

section mSolve

open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
variable (P : Patch M N) (e : Family M N)
  {F : Connection M} {G : Connection N}

theorem horizontal (h : Preserves F G e) :
    RationalSections.Horizontal P.C.t (connection P F G) (entry P e) := by
  intro x
  obtain ⟨u⟩ := inverse P.C x
  let p := Op.point P.C.U x
  obtain ⟨B,hp,_⟩ := P.C.solutions F p (Op.mem ..) (show univ ∈ 𝓝 p from univ_mem)
  let a := P.C.linear p (Op.mem ..)
  let w := fun b => B.family ((B.basis p hp).symm (a.symm (Pi.single b 1)))
  let f := fun b => read P.C (w b)
  let g : Fin P.C.r → Fin P.D.r → Pt P.C.ring → ℂ := fun b => read P.D (fun p => e p (w b p))
  have hf b j := equation P.C u (B.flat ((B.basis p hp).symm (a.symm (Pi.single b 1)))) hp j
  have hg b j := equation P.D u (h _ B.opened (w b) (B.flat _)) hp j
  have hc (b j) : f b j x = if j = b then 1 else 0 := by
    change a (B.family _ p) j = _
    rw [← B.eqn p hp,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,Pi.single_apply]
  have he (b j y) : g b j y = ∑ k, f b k y * entry P e (j,k) y := by
    have hh := congrFun (output P e y (w b _)) j
    change (∑ k, entry P e (j,k) y * f b k y) = g b j y at hh
    exact hh.symm.trans (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))
  let A := fun y => Matrix.of (fun b j => f b j (u.g y))
  have hA : A (coords P.C.t x) = 1 := by
    ext b j
    simp only [A,Matrix.of_apply,u.center,hc,Matrix.one_apply,eq_comm]
  have ha (j k) : AnalyticAt ℂ (entry P e (j,k) ∘ u.g) (coords P.C.t x) := by
    apply RationalSections.analytic_solve (M := A) (f := fun y b => g b j (u.g y))
      (u := fun y l => entry P e (j,l) (u.g y)) (fun b l => (hf b l).1)
      (by rw [hA,Matrix.det_one]; exact one_ne_zero) (fun b => (hg b j).1) ?_ k
    exact Eventually.of_forall fun y => funext fun b => (he b j _).symm
  have hb (b j) : g b j x = entry P e (j,b) x := by simp [he,hc]
  have hd (b j i) : u.slope i (f b j) = x (P.C.matrix F i j b) := by
    have hr : u.slope i (f b j) = ∑ k, x (P.C.matrix F i j k) * f b k x := (hf b j).2 i
    simp [hr,hc]
  refine ⟨u,?_⟩
  rintro ⟨j,b⟩
  refine ⟨ha j b,fun i => ?_⟩
  have hr : u.slope i (g b j) = ∑ k, x (target P G i j k) * g b k x := (hg b j).2 i
  simp only [hb] at hr
  rw [funext (he b j),product P.C u i (f b) (fun k => entry P e (j,k)) (fun k => (hf b k).1) (ha j)] at hr
  simp only [hc,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hd] at hr
  have eq := apply_connection P x.toRingHom F G i (j,b) (fun l => entry P e l x)
  refine Eq.trans ?_ eq.symm
  apply eq_sub_iff_add_eq.mpr
  change u.slope i (entry P e (j,b)) + ∑ k, x (P.C.matrix F i k b) * entry P e (j,k) x = _
  simp only [mul_comm (x (P.C.matrix F i _ b))]
  exact hr

end mSolve

end
end SharpPeriods.RationalMorphism
