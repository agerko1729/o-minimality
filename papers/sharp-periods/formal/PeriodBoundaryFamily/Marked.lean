module

public import PeriodBoundaryFamily.Geometry

@[expose] public section

/-!
# The normalization presentation uses the actual relative scheme fiber
-/

namespace SharpPeriods.BoundaryFamily

open Set Function Filter Topology CategoryTheory AlgebraicGeometry DeligneKummer

set_option autoImplicit false

noncomputable section

/-!
## The relative closed subscheme on the special fiber
-/

section d34fixed

open scoped Classical
variable {B:Type}[CommRing B]{n m:ℕ}{P:Poles B n}(M:Marks P m)
  {ι:Type}(p:Fin (m+1)→ι)

open scoped Schemes AlgebraicGeometry AffineRings
open Schemes (affine specMap along Character)
open MarkedScheme (Pt atPt base coord model)
variable [Algebra ℂ B]
open DeligneLineBase (move poles marks)
variable (x:Character B)

variable (s:Set ι)
def fixed : Ideal (Fiber M p x) :=
  ⨅j,⨅_:p j∈s,RingHom.ker (((marks x M).at' j).comp (Fiber M p x).val)
theorem fixed_iff (v:Fiber M p x) : v∈fixed M p x s ↔ ∀j,p j∈s → (marks x M).eval v.val j=0:=by
  simp only [fixed,Ideal.mem_iInf]
  rfl

theorem fixed_le : ideal M p s≤(fixed M p x s).comap (reduce M p x):=by
  intro v hv
  apply (fixed_iff M p x s (reduce M p x v)).mpr
  intro j hj
  change (marks x M).eval (move P x v.val) j=0
  rw [←agrees,(selected M p s v).mp hv j hj,map_zero]

theorem fixed_lift (v:Fiber M p x)(hv:v∈fixed M p x s) :
    ∃u∈ideal M p s,reduce M p x u=v:=by
  obtain ⟨u,rfl⟩:=reduce_surj M p x v
  let f:ι→B:=fun j=>if j∈s then M.eval u.val (pick p j) else 0
  have eqn (j:Fin (m+1))(hj:p j∈s) : f (p j)=M.eval u.val j:=by
    rw [show f (p j)=M.eval u.val (pick p (p j)) from ite_eq_left hj]
    exact (mem _ _ _).mp u.2 _ _ (p_pick p j)
  have hj (j:Fin (m+1)) : x (f (p j))=0:=by
    by_cases h:p j∈s
    · rw [eqn j h,agrees]
      exact (fixed_iff _ _ _ _ _).mp hv _ h
    rw [show f (p j)=0 from ite_eq_right h,map_zero]
  have e:reduce M p x (named M p f)=0:=by
    apply Subtype.ext
    change move P x (P.lift (M.interpolation (f ∘ p)))=0
    rw [Marks.interpolation,map_sum,map_sum]
    exact Finset.sum_eq_zero fun i _=>by
      rw [map_mul,P.constant,map_mul,DeligneLineBase.move_c,comp_apply,hj,map_zero,zero_mul]
  refine ⟨u-named M p f,?_,by rw [map_sub,e,sub_zero]⟩
  apply (selected _ _ _ _).mpr
  intro j h
  change M.eval (u.val-(named M p f).val) j=0
  rw [map_sub,Pi.sub_apply,evaluate,eqn j h,sub_self]
theorem fixed_eq : (ideal M p s).map (reduce M p x)=fixed M p x s :=by
  apply le_antisymm (Ideal.map_le_iff_le_comap.mpr (fixed_le M p x s))
  intro v hv
  obtain ⟨u,hu,rfl⟩:=fixed_lift M p x s v hv
  exact Ideal.mem_map_of_mem _ hu

abbrev selectedMap:=Ideal.quotientMapₐ (fixed M p x s) (reduce M p x) (fixed_le M p x s)
theorem selected_square : IsPullback (specMap (selectedMap M p x s)).left (Schemes.cut (fixed M p x s)).left
    (relative M p s).left (specMap (reduce M p x)).left:=by
  apply isPullback_SpecMap_of_isPushout
  apply IsPushout.mk'
  · rfl
  · intro T v w _ e
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    obtain ⟨b,rfl⟩:=Ideal.Quotient.mk_surjective a
    exact congrArg (fun c:CommRingCat.of (Fiber M p x)⟶T=>c.hom b) e
  intro T a b e
  have h (y:Ring M p) : a.hom (Ideal.Quotient.mk _ y)=b.hom (reduce M p x y):=
    congrArg (fun c:CommRingCat.of (Ring M p)⟶T=>c.hom y) e
  have H (v:Fiber M p x)(hv:v∈fixed M p x s): b.hom v=0:=by
    obtain ⟨u,hu,rfl⟩:=fixed_lift M p x s v hv
    rw [←h,Ideal.Quotient.eq_zero_iff_mem.mpr hu,map_zero]
  refine ⟨CommRingCat.ofHom (Ideal.Quotient.lift _ b.hom H),?_,rfl⟩
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro y
  obtain ⟨v,rfl⟩:=Ideal.Quotient.mk_surjective y
  exact (h v).symm

end d34fixed

/-!
## The normalization presentation uses the actual relative scheme fiber
-/

section d34mark

open scoped Classical
variable {B:Type}[CommRing B]{n m:ℕ}{P:Poles B n}(M:Marks P m)
  {ι:Type}(p:Fin (m+1)→ι)

open scoped Schemes AlgebraicGeometry AffineRings
open Schemes (affine specMap along Character)
open MarkedScheme (Pt atPt base coord model)
variable [Algebra ℂ B]
open DeligneLineBase (move poles marks)
open DeligneLineBetti (atPoint)
variable (s:Set ι)(x:Pt B)

abbrev J:=fixed M p (atPt x) s
theorem selected_iff (z:Pt (R M p x)) :
    along (incl M p x) z∈range (along (relative M p s)) ↔ z∈DeligneRationalCurves.locus (J M p s x):=by
  obtain ⟨v,rfl⟩:=(Schemes.affineHomeo _).surjective z
  change specMap v≫specMap _∈DeligneModification.mark (Schemes.cut _) ↔
    specMap v∈DeligneModification.mark (Schemes.cut _)
  rw [←Schemes.spec_comp,DeligneNormalization.cut_iff,DeligneNormalization.cut_iff]
  constructor
  · intro h w hw
    obtain ⟨u,hu,rfl⟩:=fixed_lift M p _ s w hw
    exact h hu
  intro h w hw
  exact h (fixed_le M p _ s hw)

variable [Smooth (affine B).hom]
theorem locus : (actual M p s x).V=DeligneRationalCurves.locus (J M p s x):=by
  ext z
  have h: (actual M p s x).h (send M p s x z)=z:=(actual M p s x).h.apply_symm_apply z
  calc
    _ ↔ (actual M p s x).h (send M p s x z)∈(actual M p s x).V := by rw [h]
    _ ↔ _ := ((actual M p s x).small_mark _).symm.trans (selected_iff M p s x z)

end d34mark

end
end SharpPeriods.BoundaryFamily
