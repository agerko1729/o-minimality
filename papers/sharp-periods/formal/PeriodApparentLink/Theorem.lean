module

public import PeriodApparentLink.Germs

@[expose] public section

/-!
# The unique continuation of a comparison of local systems
-/

namespace SharpPeriods.ApparentLink

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods ApparentPeriods ApparentComplement

set_option autoImplicit false

noncomputable section

/-!
## Existence and uniqueness of the comparison on the full neighborhood
-/

section kExtend

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S X : Schemes.Space} [Smooth S.hom] [Smooth X.hom]
  {M : X.left.Modules} [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  (P : Pair S) {Y : Type} [TopologicalSpace Y] (i : Y → Schemes.Point X)
  (j : Schemes.Point X → Schemes.Point S) (F : Connection M)

variable {P i j F}
namespace Partial
variable (e : Partial P i j F) (hi : ConnectedLift i) (hj : Continuous j)

def agrees (E : Link P j F) := ∀ a, E.cycle (i a) = e.cycle a

include hi hj in
theorem exists_link : ∃ E : Link P j F, e.agrees E := by
  choose b hb using e.exists_germ hi hj
  let E : Link P j F := {
    cont := hj
    cycle := b
    flat := by
      intro U hU c hc
      apply RationalTransport.localized
      intro x hx
      obtain ⟨W,w,hw,hx',hh,he,hg⟩ := hb x U hU hx c hc
      refine ⟨W,hx',w,hh,?_⟩
      filter_upwards [hw.mem_nhds hx',(hU.preimage hj).mem_nhds hx] with y hy hy'
      obtain ⟨V,v,hv,hy'',hf,he',hg'⟩ := hb y U hU hy' c hc
      rw [← he']
      exact unique hi hv hw hy'' hy hf hh fun t ht ht' => (hg' t ht).trans (hg t ht').symm }
  refine ⟨E,fun a => LinearEquiv.ext fun c => ?_⟩
  obtain ⟨A,hA⟩ := betti P (j (i a))
  obtain ⟨u,hu⟩ := (A.basis _ hA).surjective c
  rw [A.eqn] at hu
  obtain ⟨W,w,_,hx,_,he,hg⟩ := hb (i a) A.O A.opened hA _ (A.flat u)
  rw [← hu]
  exact he.symm.trans (hg a hx)

include hi in
theorem unique_link (E D : Link P j F) (he : e.agrees E) (hd : e.agrees D) : E = D := by
  have hh : E.cycle = D.cycle := by
    funext x
    apply LinearEquiv.ext
    intro c
    obtain ⟨A,hA⟩ := betti P (j x)
    obtain ⟨u,hu⟩ := (A.basis _ hA).surjective c
    rw [A.eqn] at hu
    rw [← hu]
    have hO := A.opened.preimage E.cont
    exact unique hi hO hO hA hA (E.flat _ A.opened _ (A.flat u)) (D.flat _ A.opened _ (A.flat u))
      (fun y _ _ => congrArg (fun z : P.cycles (j (i y)) ≃ₗ[ℂ] Dual M (i y) => z _) ((he y).trans (hd y).symm))
  cases E
  cases D
  cases hh
  rfl

include hi hj in
theorem extends_unique : ∃! E : Link P j F, e.agrees E := by
  obtain ⟨E,hE⟩ := e.exists_link hi hj
  exact ⟨E,hE,fun D hD => e.unique_link hi D E hD hE⟩
end Partial

end kExtend

/-!
## Comparison of an algebraic extension with the same cycles
-/

section kRestrict

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S X : Schemes.Space} [Smooth S.hom] [Smooth X.hom]
  {M : X.left.Modules} [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  (P : Pair S) {Y : Type} [TopologicalSpace Y] (i : Y → Schemes.Point X)
  (j : Schemes.Point X → Schemes.Point S) (F : Connection M)

variable {P i j F} {Z : Schemes.Space} {N : Z.left.Modules}
  {g : Schemes.Point Z → Schemes.Point X} {G : Connection N}

def fromMap (h : ArithmeticPullback.Identifies G F id g) (e : Link P (j ∘ g) G) : Partial P g j F where
  cycle z := (e.cycle z).trans (h.equiv z)
  flat U hU s hs γ hγ ht := h.carry γ hγ (fun t => e.cycle (γ t) (s (j (g (γ t)))))
    (fun t => ⟨_,hU.preimage e.cont,ht t,_,e.flat U hU s hs,.of_forall fun _ => rfl⟩)

theorem continue_link (h : ArithmeticPullback.Identifies G F id g) (e : Link P (j ∘ g) G)
    (hg : ConnectedLift g) (hj : Continuous j) :
    ∃! E : Link P j F, ∀ x, E.cycle (g x) = (e.cycle x).trans (h.equiv x) :=
  (fromMap h e).extends_unique hg hj

variable (P) (p : X ⟶ S) (q : Z ⟶ X)
theorem fromScheme (h : ArithmeticPullback.Identifies G F id (Schemes.along q))
    (e : Link P (Schemes.along (q ≫ p)) G) (hg : ConnectedLift (Schemes.along q)) :
    Nonempty (Link P (Schemes.along p) F) := by
  rw [Schemes.along_comp] at e
  obtain ⟨E,_,_⟩ := continue_link h e hg (Schemes.continuous_along p)
  exact ⟨E⟩

end kRestrict

/-!
## The unique continuation of a comparison of local systems
-/

section kTheorem

open scoped Classical Topology AlgebraicGeometry Schemes AffineArithmetic
open FreeConnection
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)
  {A B : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] (q : A) [IsLocalization.Away q B]
  {n : ℕ} (C : Coframe.Coordinates ℂ A (Fin n)) (j : space A ⟶ S)
  {M : (space A).left.Modules} [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  {N : (space B).left.Modules} {F : Connection N} {G : Connection M}

include C in
theorem principal (hq : IsRegular q) (e : Link P (Schemes.along (ApparentFrames.inclusion A B ≫ j)) F)
    (t : ArithmeticPullback.Identifies F G id (Schemes.along (ApparentFrames.inclusion A B))) :
    Nonempty (Link P (Schemes.along j) G) :=
  fromScheme P j _ t e (ApparentComplement.principal q (AffineArithmetic.coordinates C) hq)

def Claims : Prop :=
  ∀ (S X : Schemes.Space) [Smooth S.hom] [Smooth X.hom] (P : Pair S) (M : X.left.Modules)
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (Y : Type) [TopologicalSpace Y]
    (i : Y → Schemes.Point X) (j : Schemes.Point X → Schemes.Point S) (F : Connection M)
    (e : Partial P i j F), ConnectedLift i → Continuous j → ∃! E : Link P j F, e.agrees E

theorem verified : Claims := by
  intro S X _ _ P M _ _ Y _ i j F e hi hj
  exact e.extends_unique hi hj

end kTheorem

end
end SharpPeriods.ApparentLink
