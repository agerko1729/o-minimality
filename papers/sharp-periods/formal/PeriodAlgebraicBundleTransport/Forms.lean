module

public import PeriodAlgebraicBundleRealization

@[expose] public section

/-! # Representatives horizontal modulo two base differentials -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTransport

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
open AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization AlgebraicBundleSheet
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} {S : Rings K G}
    [∀i,Algebra.Smooth K (S.R i)] {k : ℕ} (A : Ready S k)

abbrev P := (F A).O
abbrev mats := Fin A.r → S.absolute.E
def coefficients (v : mats A) (a : Fin A.r) (i : Fin A.n) :=
  ∑ b,(F A).act (matrix A i a b) (v b)

structure Forms where
  v : mats A
  z : Fin A.r → S.rel.Z
  proj : ∀ a,(P A).π.f (v a) = (z a).val
  repr : ∀ a,S.rel.cls (z a) = (A.v a).val
  u : Fin A.r → Fin A.n → Fin A.n → S.absolute.E
  eqn : ∀ a,S.absolute.d (v a) =
    (P A).sum (fun i => coefficients A v a i + (P A).sum (u a i))

theorem forms : Nonempty (Forms A) := by
  let B := F A
  let D := P A
  choose x y h hy using fun a => D.exists_witness (A.v a).val
  let z (a) : S.rel.Z := ⟨D.π.f (x a),D.basis (h a)⟩
  let g (a i) : S.rel.Z := ⟨D.π.f (y a i),D.slots (h a) i⟩
  let t (a i) : S.rel.Z := ∑ b,(B.mul (matrix A i a b)).z (z b)
  have hz (a) : S.rel.cls (z a) = (A.v a).val := hy a
  have eq (a i) : S.rel.cls (g a i) = S.rel.cls (t a i) := by
    change D.next (h a) i = _
    rw [← D.apply,hy]
    have he := congrArg Subtype.val (AlgebraicBundleRealization.coefficients A i a)
    simp only [Submodule.coe_sum] at he
    change _ = S.rel.cls (∑ b,(B.mul _).z (z b))
    rw [map_sum]
    refine he.trans (Finset.sum_congr rfl fun j _ => ?_)
    exact (congrArg (B.mul (matrix A i a j)).h (hz j).symm).trans ((B.mul _).cls _)
  choose c hc using fun a i => (S.rel.equality _ _).mp (eq a i)
  choose w hw using fun a i => D.onto (c a i)
  let v a := x a+D.sum (w a)
  let b a i := y a i-S.absolute.d (w a i)
  have hv (a) : D.π.f (v a) = (z a).val := by
    unfold v;rw [map_add,D.null,add_zero]
  have hb (a) : S.absolute.d (v a) = D.sum (b a) := by
    unfold v;rw [map_add,h a,D.derivative,← sub_eq_add_neg,← map_sub];rfl
  have e (a i) : D.π.f (b a i - coefficients A v a i)=0 := by
    rw [map_sub D.π.f, show D.π.f (b a i) = D.π.f (y a i)-D.π.f (S.absolute.d (w a i)) from map_sub D.π.f _ _,← D.π.chain,hw,hc]
    unfold coefficients
    change (g a i).val-((g a i).val-(t a i).val)-_=0
    rw [sub_sub_cancel (g a i).val (t a i).val,map_sum D.π.f]
    refine (sub_eq_zero (a := (t a i).val)).mpr ?_
    unfold t;rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [B.project,hv];rfl
  choose u hu using fun a i => D.exact _ (e a i)
  refine ⟨v,z,hv,hz,u,fun a => ?_⟩
  rw [hb]
  congr 1
  funext i
  rw [hu];abel

end SharpPeriods.AlgebraicBundleTransport
