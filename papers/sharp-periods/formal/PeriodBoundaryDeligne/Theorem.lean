module

public import PeriodBoundaryDeligne.Enlarging

@[expose] public section

/-!
# Characterization and uniqueness without filtration bounds
-/

namespace SharpPeriods.BoundaryDeligne

open Set Function Topology CategoryTheory RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Compatibility with the mixed structures of marked lines
-/

section d63candidate

open scoped Classical Schemes AffineRings
open DeligneRationalCurves (Points locus move Valid)
open DeligneLineBetti (distinct)
open Schemes (Point affine along specMap)
open Cycles.Transport (pair)
open BoundaryCanonical (Sub Vec Probe tests tested forget contribution pulls)
open BoundaryRelative (Closed Ready Peel intrinsic check)
open BoundarySupport (Off)
variable {R:Type}[CommRing R][Algebra ℂ R]{V D:Set (Points R)}
open DeligneGeometry (Mixed)
open DeligneTate (weight flag)

abbrev Structure (D:Set (Points R)):=Mixed (lattice (pair D) 1)
abbrev line (A:Probe R):=DeligneLineHodge.mixed (distinct A.M)
def Probes (s:Structure D):=∀(A:Probe R)(h:A.Hits D),s.Maps (line A) (pull 1 (A.arrow h))

/-- Compatibility after all finite enlargements of the relative subset.
Only morphisms of mixed structures are required, with the usual absolute
and relative integral Betti lattices. On punctured lines the target
structure is given by logarithmic forms and the marked-point contribution. -/
def Functorial (s:Structure V):Prop:=∀(D:Set (Points R))(_: (D\V).Finite)(h:V⊆D),
    ∃t:Structure D,t.Maps s (forget h) ∧ Probes t

theorem included (b:Bool):intrinsic V b≤tested V b:=by
  intro v hv
  have t:V⊆V:=Subset.rfl
  obtain ⟨w,hw,rfl⟩:=check.mp hv V (by simp) t
  apply tests.mpr
  intro A h
  have e:A.arrow h≫DeligneFiniteMarks.arrow t=A.arrow h:=by ext <;>rfl
  have q:=BettiModel.compound (A.arrow h) (DeligneFiniteMarks.arrow t) 1 w
  rw [e] at q
  exact q ▸ tests.mp hw A h

theorem probes (s:Ready V):Probes s.mixed:=by
  intro A a
  exact DeligneTate.maps s.full s.rational s.compl (DeligneLineHodge.full (distinct A.M))
    (DeligneLineHodge.rational (distinct A.M)) A.compl _
    (fun _ h=>RationalHodge.integral _ (integral_pull _ _ h))
    (fun _ h=>tests.mp (included false h) A a) (fun _ h=>tests.mp (included true h) A a)

theorem restricts (s:Ready D)(t:Ready V)(h:V⊆D):s.mixed.Maps t.mixed (forget h):=by
  have a:along (specMap (AlgHom.id ℂ R))=id:=by
    funext x
    change x≫specMap (AlgHom.id ℂ R)=x
    rw [Schemes.spec_id,Category.comp_id]
  have e:Valid (AlgHom.id ℂ R) V D:=fun x hx=>by rw [a];exact h hx
  have u:move _ e=DeligneFiniteMarks.arrow h:=by
    apply Cycles.Transport.pair_ext
    ext x
    exact congrFun a x
  unfold BoundaryCanonical.forget
  rw [←u]
  exact s.maps t _ e

theorem existence [Algebra.FiniteType ℂ R](I:Ideal R)(h:Off ℂ I):Functorial (ready I h).mixed:=by
  intro D t e
  let r:=larger I h e ((show Closed (locus I) from ⟨I,rfl⟩).larger e t)
  exact ⟨r.mixed,restricts r _ e,probes r⟩

end d63candidate

/-!
## Strictness uniquely determines the weights and Hodge filtration
-/

section d63det

open scoped Classical Schemes AffineRings
open DeligneRationalCurves (Points locus move Valid)
open DeligneLineBetti (distinct)
open Schemes (Point affine along specMap)
open Cycles.Transport (pair)
open BoundaryCanonical (Sub Vec Probe tests tested forget contribution pulls)
open BoundaryRelative (Closed Ready Peel intrinsic check)
open BoundarySupport (Off)
variable {R:Type}[CommRing R][Algebra ℂ R]{V D:Set (Points R)}
open DeligneGeometry (Mixed)
open DeligneTate (weight flag)

def step {E:Type}[AddCommGroup E][Module ℂ E]{L:Set E}(s:Mixed L)(q:Bool)(n:ℤ):=
  if q then s.F n else s.W n
variable (c:Closed V)(s:Structure V)(h:Functorial s)
include c h
theorem detect (q b:Bool)(n:ℤ)(u:∀A:Probe R,step (line A) q n≤A.sub b):
    step s q n≤ intrinsic V b:=by
  let _:=DeligneModification.hausdorff (affine R)
  intro v hv
  apply check.mpr
  intro D t a
  have:=t.to_subtype
  have e:Surjective (forget a):=lifts c.closed t.isClosed a 0
  obtain ⟨M,f,g⟩:=h D t a
  have z:(step M q n).map (forget a)=step s q n:=by
    cases q
    · exact (f.identifies e n).2
    exact (f.identifies e n).1
  obtain ⟨y,hy,rfl⟩:=z.ge hv
  refine ⟨y,tests.mpr (fun A t'=>u A ?_),rfl⟩
  cases q
  · exact (g A t').weight n hy
  exact (g A t').hodge n hy

variable (r:Ready V)
theorem weighted (n:ℤ):s.W n≤r.mixed.W n:=by
  change _≤weight _ n
  unfold weight
  split_ifs with e k
  · have h' (b:Bool):s.W n≤ intrinsic V b:=detect c s h false b n (by
      intro A
      change weight _ _≤_
      rw [weight,ite_eq_left e]
      exact bot_le)
    exact (le_inf (h' false) (h' true)).trans r.compl.disjoint.le_bot
  · refine detect c s h false false n fun A=>?_
    change weight _ _≤_
    rw [weight,ite_eq_right e,ite_eq_left k]
    exact le_rfl
  exact le_top

theorem filtered (n:ℤ):s.F n≤r.mixed.F n:=by
  change _≤flag _ n
  unfold flag
  split_ifs with e k
  · exact le_top
  · refine detect c s h true true n fun A=>?_
    change flag _ _≤_
    rw [flag,ite_eq_right e,ite_eq_left k]
    exact le_rfl
  have h' (b:Bool):s.F n≤ intrinsic V b:=detect c s h true b n (by
    intro A
    change flag _ _≤_
    rw [flag,ite_eq_right e,ite_eq_right k]
    exact bot_le)
  exact (le_inf (h' false) (h' true)).trans r.compl.disjoint.le_bot

theorem identifies:s=r.mixed:=Mixed.independent (weighted c s h r) (filtered c s h r)

end d63det

/-!
## Characterization and uniqueness without filtration bounds
-/

section d63sum

open scoped Classical Schemes AffineRings
open DeligneRationalCurves (Points locus move Valid)
open DeligneLineBetti (distinct)
open Schemes (Point affine along specMap)
open Cycles.Transport (pair)
open BoundaryCanonical (Sub Vec Probe tests tested forget contribution pulls)
open BoundaryRelative (Closed Ready Peel intrinsic check)
open BoundarySupport (Off)
variable {R:Type}[CommRing R][Algebra ℂ R]{V D:Set (Points R)}
open DeligneGeometry (Mixed)
open DeligneTate (weight flag)

theorem unique [Algebra.FiniteType ℂ R](I:Ideal R)(h:Off ℂ I):∃!s:Structure (locus I),Functorial s:=
  ⟨(ready I h).mixed,existence I h,fun t e=>identifies ⟨I,rfl⟩ t e _⟩

structure Claims:Prop where
  enlargement:∀{X:Type}[TopologicalSpace X]{A B:Set X},IsClosed A→IsClosed (B\A)→
    ∀[DiscreteTopology ↥(B\A)](h:A⊆B)(n:ℕ),Mono ((integral (n+1)).map (DeligneFiniteMarks.arrow h)) ∧
      Surjective (pull (n+1) (DeligneFiniteMarks.arrow h))
  independent:∀{R:Type}[CommRing R][Algebra ℂ R]{V:Set (Points R)},Closed V→
    ∀s:Structure V,Functorial s→∀r:Ready V,s=r.mixed
  rational:∀{R:Type}[CommRing R][Algebra ℂ R][Algebra.FiniteType ℂ R](I:Ideal R),Off ℂ I→
    (∃r:Ready (locus I),Functorial r.mixed) ∧ ∃!s:Structure (locus I),Functorial s

theorem verified:Claims:=⟨fun a b _ h n=>⟨mono a b h n,lifts a b h n⟩,@identifies,
  fun I h=>⟨⟨ready I h,existence I h⟩,unique I h⟩⟩

end d63sum

end
end SharpPeriods.BoundaryDeligne
