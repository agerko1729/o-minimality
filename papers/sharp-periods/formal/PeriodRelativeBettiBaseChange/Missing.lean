module

public import PeriodRelativeBettiBaseChange.Higher
public import PeriodRelativeBettiZero.Topology

@[expose] public section

/-!
# The zeroth direct image detects limits outside the image of a nonproper map
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry LongExact Schemes Opposite
open Set Cycles.Transport
open scoped Schemes Classical
attribute [local instance] HasDerivedCategory.standard

namespace Example

abbrev one := Cycles.Transport.pair (∅ : Set Unit)

def pointValue : cohom ℚ one 0 :=
  (Scalar.identify ℚ one 0).symm ((Zero.basis (singularPair one) ℚ).constr ℚ (fun _ => (1 : ℚ)))

theorem nonzero : pointValue ≠ 0 := by
  let u : Zero.indices one := (Zero.unmarked one).symm
    ⟨ZerothHomotopy.mk (),fun ⟨a,_⟩ => a.2⟩
  let b := Zero.basis (singularPair one) ℚ
  intro h
  have e := congrArg (fun x => Scalar.identify ℚ one 0 x (b u)) h
  apply one_ne_zero (α := ℚ)
  have hv : Scalar.identify ℚ one 0 pointValue = b.constr ℚ (fun _ => (1 : ℚ)) :=
    (Scalar.identify ℚ one 0).apply_symm_apply _
  have hk := b.constr_basis ℚ (fun _ => (1 : ℚ)) u
  have hs : (Scalar.identify ℚ one 0 0) (b u) = 0 := DFunLike.congr_fun (map_zero (Scalar.identify ℚ one 0)) _
  exact hk.symm.trans ((DFunLike.congr_fun hv _).symm.trans (e.trans hs))

theorem empty (P : TopPair.{0}) (h : IsEmpty P.right) : Subsingleton (cohom ℚ P 0) := by
  let b := Zero.basis (singularPair P) ℚ
  refine ⟨fun x y => (Scalar.identify ℚ P 0).injective (b.ext fun j => ?_)⟩
  obtain ⟨v,_⟩ := Zero.some_vertex ℚ j
  exact (h.false (TopCat.toSSetObj₀Equiv v)).elim

variable {S : Space} [LocallyOfFiniteType S.hom] (A : Position S) (h : A.k = 0)
  (x : Point S) (hm : IsEmpty (Point A.Y))

include hm in
def toPoint (U : Opens (Point S)) : A.space.tube U ⟶ one :=
  ofMap (.const _ ()) (fun _ ⟨y,_⟩ => (hm.false y).elim)

include hm h in
theorem missing (hx : x ∈ closure (range (along A.p))) (hn : x ∉ range (along A.p)) : ¬Good A x := by
  rcases A with ⟨P,k⟩
  change k = 0 at h
  subst k
  let B : Position S := ⟨P,0⟩
  let U : Opens (Point S) := ⊤
  let a := toPoint B hm U
  let v : (pre B).obj (op U) := (contra 0).map a.op pointValue
  let w := (pre B).germ U x (mem_univ _) v
  have e : IsEmpty (B.space.pair x).right :=
    ⟨fun t => hn ⟨_,((B.space.iso x).hom.hom.right t).2⟩⟩
  let _ : Subsingleton (B.fiber x) := empty _ e
  intro hg
  have hi := ((ConcreteCategory.isIso_iff_bijective _).mp ((iff_before B x).mp hg)).1
  have eq : w = (pre B).germ U x (mem_univ _) 0 := hi (Subsingleton.elim _ _)
  obtain ⟨V,hv,j,_,he⟩ := (pre B).germ_eq x _ _ v 0 eq
  obtain ⟨_,hy,z,rfl⟩ := mem_closure_iff.mp hx V V.isOpen hv
  let b : one ⟶ B.space.tube V := ofMap (.const _ ⟨(along B.p z,z),hy,rfl⟩) (fun _ h => h.elim)
  let c := B.space.enlarge (leOfHom j)
  have fac : b ≫ c ≫ a = 𝟙 one := pair_ext (ConcreteCategory.hom_ext _ _ fun _ => rfl)
  have hp : (contra 0).map a.op ≫ (contra 0).map c.op ≫ (contra 0).map b.op = 𝟙 _ := by
    rw [← Functor.map_comp,← Functor.map_comp,← op_comp,← op_comp,Category.assoc,fac,op_id,CategoryTheory.Functor.map_id]
  have hk : (contra 0).map c.op v = 0 := he.trans (map_zero _)
  exact nonzero ((ConcreteCategory.congr_hom hp pointValue).symm.trans ((congrArg ((contra 0).map b.op) hk).trans (map_zero _)))

end Example

end SharpPeriods.RelativeBetti.BaseChange
