module

public import PeriodBoundaryFamily.Theorem

@[expose] public section

/-!
# Rational normalized periods on every integral path between tied sections
-/

namespace SharpPeriods.BoundarySplitting

open Set Function Filter Topology CategoryTheory RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Integral cycles from arcs on a moving normalization
-/

section d35routes

open scoped Classical
open BoundaryPinching (Labeled)
open PathCocycles (Arc)
open PathHomology (path image Returns)
open MarkedLine (Line V Cuts)
open DeligneLineHodge (F₁ W₀)
open DeligneLineExtension (Torsion normalized)
open PuncturePeriods (turn)
variable {S X:Type}[TopologicalSpace S][TopologicalSpace X]{m n:ℕ}
  {F:MarkedMotion.Family S n m}{B:Family S X}
  (q:Labeled F B)(x:S)

def upper:=(F₁ (F.distinct x)).map (q.field 1 x)
def lower:=(W₀ (F.distinct x)).map (q.field 1 x)
def Tie (i j:Fin (m+1)):=q.tag x i=q.tag x j ∨
  q.tag x i∈Labeled.small x ∧ q.tag x j∈Labeled.small x
def Test:=∀i j:Fin (m+1),Tie q x i j → ∀k:Fin n,Torsion ((F.b x j-F.a x k)/(F.b x i-F.a x k))

abbrev push:=q.normalize.pair x
abbrev add:=DeligneFiniteMarks.arrow (q.inside x)

theorem evaluate (u:q.markedPair.V 1 x) :
    q.field 1 x (q.compare 1 x u)=backward 1 (B.iso x) (pull 1 (add q x) u) := by
  rw [q.projects,q.add_eq]
  exact BettiModel.compound _ _ _ _

variable (p:Arc (Line (F.a x)))
abbrev transit:=image (push q x) p
abbrev Allowed:=Returns (B.bundle.fiber x) (transit q x p)
abbrev through (e:Allowed q x p) := path (B.pair x) ℤ (image (B.iso x).inv (transit q x p)) (e.image _)
theorem integral (h:Returns (F.space.pair x) p)(e:Allowed q x p)(v:V (F.a x) (F.b x)) :
    q.field 1 x v (inc (B.pair x) 1 (through q x p e))=v (path _ ℂ p h):=by
  obtain ⟨u,rfl⟩:=(q.compare 1 x).surjective v
  rw [through,PathHomology.integer,←PathHomology.map_path ℂ (B.iso x).inv (transit q x p) e,evaluate]
  change (backward 1 (B.iso x)).symm ((backward 1 (B.iso x)) (pull 1 (add q x) u)) (path _ ℂ _ _)=_
  rw [LinearEquiv.symm_apply_apply]
  change u (PathHomology.push ℂ (add q x) (path _ ℂ (transit q x p) e))=
    u (PathHomology.push ℂ (push q x) (path _ ℂ p h))
  exact (congrArg u (PathHomology.map_path ℂ (add q x) (transit q x p) e)).trans
    (congrArg u (PathHomology.map_path ℂ (push q x) p h)).symm

theorem loop (e:p 1=p 0):Allowed q x p:=.inl (congrArg (q.normal x) e)
theorem tied {i j:Fin (m+1)}(e:Tie q x i j)
    (hi:p 0=(F.distinct x).mark i)(hj:p 1=(F.distinct x).mark j) :Allowed q x p:=by
  have a:transit q x p 0=q.tag x i:=congrArg (q.normal x) hi
  have b:transit q x p 1=q.tag x j:=congrArg (q.normal x) hj
  rcases e with e|⟨u,v⟩
  · exact .inl (b.trans (e.symm.trans a.symm))
  right
  exact ⟨⟨⟨_,u⟩,a.symm⟩,⟨⟨_,v⟩,b.symm⟩⟩

end d35routes

/-!
## Rational normalized periods on every integral path between tied sections
-/

section d35necessary

open scoped Classical
open BoundaryPinching (Labeled)
open PathCocycles (Arc)
open PathHomology (path image Returns)
open MarkedLine (Line V Cuts)
open DeligneLineHodge (F₁ W₀)
open DeligneLineExtension (Torsion normalized)
open PuncturePeriods (turn)
variable {S X:Type}[TopologicalSpace S][TopologicalSpace X]{m n:ℕ}
  {F:MarkedMotion.Family S n m}{B:Family S X}
  (q:Labeled F B)(x:S)

variable (e:RationalHodge.Rational (lattice (B.pair x) 1) (upper q x))
include e

theorem every (k:Fin n)(p:Arc (Line (F.a x)))
    (h:Returns (F.space.pair x) p)(l:Allowed q x p) :
    ∃c:ℚ,(c:ℂ)=normalized (F.distinct x) k (path _ ℂ p h):=by
  obtain ⟨g,hg⟩:=Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α:=ℂ))
  let t:=F.distinct x
  let w:=normalized t k
  have hw:w∈F₁ t:=DeligneLineExtension.inside t k
  obtain ⟨_,⟨v,hv,rfl⟩,he⟩:= DeligneLineExtension.projects (f:=inc (B.pair x) 1) e
    (q.field 1 x w) ⟨w,hw,rfl⟩ g
  have E (c:Arc (Line (F.a x)))(hc:Returns (F.space.pair x) c)(a:Allowed q x c) :
      v (path _ ℂ c hc)=(g (w (path _ ℂ c hc)):ℂ):=
    (integral q x c hc a v).symm.trans ((he (through q x c a)).trans
      (congrArg (fun u=>(g u:ℂ)) (integral q x c hc a w)))
  let s:=MarkedLine.cuts t
  change V (F.a x) (F.b x) at v
  have b:v-w∈W₀ t:=by
    apply (DeligneLineHodge.circles t s _).mpr
    intro j
    have d:v (s.cycle ℂ (.inr j))=(g (w (s.cycle ℂ (.inr j))):ℂ):=
      E _ (s.returns (.inr j)) (loop q x _ (s.radius j).returns)
    change v _-normalized t k _=0
    rw [d,show w=normalized t k from rfl,DeligneLineExtension.loop]
    split <;>simp [hg]
  have identity:v=w:=sub_eq_zero.mp (Submodule.disjoint_def.mp
    (DeligneLineHodge.splitting t).disjoint _ b ((F₁ t).sub_mem hv hw))
  rw [identity] at E
  exact ⟨_,(E p h l).symm⟩

theorem necessary : Test q x:=by
  intro i j h k
  let _:=PuncturePeriods.connected (F.a x)
  let t:=F.distinct x
  let γ:=PathConnectedSpace.somePath (t.mark i) (t.mark j)
  let p:=γ.toContinuousMap
  have a:Returns (F.space.pair x) p:=by
    right
    exact ⟨⟨⟨_,t.member i⟩,γ.source.symm⟩,⟨⟨_,t.member j⟩,γ.target.symm⟩⟩
  obtain ⟨c,hc⟩:=every q x e k p a (tied q x p h γ.source γ.target)
  let u:=PathCocycles.dlog (PuncturePeriods.pole (F.a x) k) p
  have v:Complex.exp u=(F.b x j-F.a x k)/(F.b x i-F.a x k):=by
    have hp:=PathCocycles.increment_exp ((PuncturePeriods.pole (F.a x) k).comp p)
      (fun _=> PuncturePeriods.pole_ne (F.a x) k _)
    change Complex.exp u=((γ 1).val-F.a x k)/((γ 0).val-F.a x k) at hp
    rw [γ.source,γ.target] at hp
    exact hp
  rw [←v,DeligneLineExtension.exponential]
  exact ⟨c,hc.trans (congrArg (turn⁻¹ * ·) (MarkedLine.omega_value t k p a))⟩

end d35necessary

end
end SharpPeriods.BoundarySplitting
