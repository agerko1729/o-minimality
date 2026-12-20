module

public import PeriodAlgebraicBundleRealization.Operator

@[expose] public section

/-! # Change of coordinates for Gauss–Manin -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRealization

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleSheet
namespace Transfer
variable {n m : ℕ} {D : Coframe.Coordinates ℂ K (Fin n)} {E : Coframe.Coordinates ℂ L (Fin m)}
    {A B C H : System} (X : Family D A B) (Y : Family E C H) (u : K →ₐ[ℂ] L)
    (p : Map A C) (q : Map B H)
theorem coordinate (j v) : A.d (X.act (D.x j) v) = X.ω j v + X.act (D.x j) (A.d v) := by
  rw [X.product];congr 1
  change ∑ i,X.ω i (X.act ((D.frame i).op (D.x j)) v) = _
  rw [Finset.sum_eq_single j]
  · rw [D.dual,ite_eq_left rfl,map_one];rfl
  · intro i _ e;rw [D.dual,ite_eq_right e,map_zero,LinearMap.zero_apply,map_zero]
  simp

structure Compatible : Prop where
  projection : ∀ v,Y.π.f (p.f v) = q.f (X.π.f v)
  scale : ∀ b v,Y.act (u b) (p.f v) = p.f (X.act b v)
variable {X Y u p q} (h : Compatible X Y u p q)
abbrev jac (u : K →ₐ[ℂ] L) (D : Coframe.Coordinates ℂ K (Fin n)) (E : Coframe.Coordinates ℂ L (Fin m)) i j :=
  diff E i (u (D.x j))
include h in
theorem Compatible.wedge (j v) : p.f (X.ω j v) = ∑ i, Y.ω i (Y.act (jac u D E i j) (p.f v)) := by
  have e := congrArg p.f (coordinate X j v)
  rw [map_add,← p.chain,← h.scale,Y.product,p.chain,h.scale] at e
  exact (add_right_cancel e).symm
include h in
theorem Compatible.witness {v w} (e : X.O.Witness v w) :
    Y.O.Witness (p.f v) (fun i => ∑ j, Y.act (jac u D E i j) (p.f (w j))) := by
  unfold Sequence.Witness;rw [p.chain,e]
  simp only [Sequence.sum_eq,map_sum,h.wedge]
  rw [Finset.sum_comm]
include h in
theorem Compatible.derivative (i x) : Y.op i (q.h x) = ∑ j,Y.action (jac u D E i j) (q.h (X.op j x)) := by
  obtain ⟨v,w,e,rfl⟩ := X.O.exists_witness x
  let t := h.witness e
  have c : q.h (X.O.cls e) = Y.O.cls t := congrArg H.cls (Subtype.ext (h.projection v).symm)
  rw [c,Y.O.apply]
  have b (j) : Y.action (jac u D E i j) (q.h (X.op j (X.O.cls e))) =
      H.cls ((Y.mul (jac u D E i j)).z (q.z (X.O.slot e j))) := by rw [X.O.apply];rfl
  simp only [b,← map_sum]
  apply congrArg H.cls;apply Subtype.ext
  rw [Submodule.coe_sum]
  change Y.π.f (∑ j,Y.act (jac u D E i j) (p.f (w j))) = ∑ j,Y.rel (jac u D E i j) (q.f (X.π.f (w j)))
  simp only [map_sum,Y.project,h.projection]
end Transfer

end SharpPeriods.AlgebraicBundleRealization


end

/-! ## Base change of the free Gauss–Manin connection -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRealization

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleSheet
open Transfer
variable {S : Rings K G} {T : Rings L G} {u : K →ₐ[ℂ] L}
    [∀i,Algebra.Smooth K (S.R i)] [∀i,Algebra.Smooth L (T.R i)] {k : ℕ}
    (A : Ready S k) (B : Ready T k) (v : Morphism u S T)
theorem compatible : Transfer.Compatible (F A) (F B) u v.abs.total v.rel where
  projection x := funext fun i => funext fun n => v.project i n (x i n)
  scale b x := funext fun i => funext fun n => by
    change algebraMap L (T.R i) (u b) • DeRham.pull (v.map i) n (x i n) =
      DeRham.pull (v.map i) n (algebraMap K (S.R i) b • x i n)
    rw [DeRham.pull_smul,v.base]
theorem change (i x) :
    (W B).d i (v.coho k x) = ∑ j,restricted T k (jac u A.D B.D i j) (v.coho k ((W A).d j x)) := by
  apply Subtype.ext;rw [Submodule.coe_sum]
  exact (compatible A B v).derivative i x.val

variable (L) [Algebra K L] [IsScalarTower ℂ K L] (a : K) [IsLocalization.Away a L]
    {m : ℕ} (E : Coframe.Coordinates ℂ L (Fin m))
abbrev Shift : Ready (tensor L S) k where
  n := m
  D := E
  free := by
    obtain ⟨r,b,h⟩ := A.free
    exact ⟨r,_,(Open.extend L S a).frame h⟩
  r := A.r
  v := (incl L S).coho k ∘ A.v
  basis := (Open.degree L S a k).frame A.basis

theorem basis_change (b) :
    (incl L S).coho k (basis A b) = basis (Shift L A a E) (Open.base L ∘ b) :=
  Semi.sum ((incl L S).graded k) b A.v
variable [∀i,Algebra.Smooth L ((tensor L S).R i)]
theorem rate (i b) : der (Shift L A a E) i (Open.base L ∘ b) =
    ∑ j, jac (Open.base L) A.D E i j • ((Open.base L) ∘ der A j b) := by
  let B := Shift L A a E
  apply (basis B).injective
  rw [sends,← basis_change L A a E,change A B,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mult,← basis_change L A a E,sends]

end SharpPeriods.AlgebraicBundleRealization
