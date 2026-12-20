module

public import PeriodBoundaryPinching.Theorem
public import PeriodBoundaryTrace.Theorem
public import PeriodDeligneModification

@[expose] public section

/-!
# Excision on families of separated schemes
-/

namespace SharpPeriods.BoundaryExcision

open Set Function Filter Topology CategoryTheory AlgebraicGeometry GeometricPeriods RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Transfer of admissibility with an integral Betti identification
-/

section d58eq

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along)
open RationalHodge (Agrees)
open MixedComparison (V)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
variable {S:Schemes.Space}[Smooth S.hom](P Q:Pair S)
/-- An integral identification over precisely the same base, in its
covariant homology convention. -/
structure Comparison where
  t:∀x,Q.cycles x≃ₗ[ℂ]P.cycles x
  transport:∀{x y}(γ:Path x y){a b},Q.Travels γ a b → P.Travels γ (t x a) (t y b)
  integral:∀x,Agrees (t x).symm.dualMap (Q.lattice.carrier x) (P.lattice.carrier x)

variable {P Q}(t:Comparison P Q)
namespace Comparison
abbrev e (x:Point S):V Q x ≃ₗ[ℂ] V P x:=(t.t x).symm.dualMap

private theorem same {u:Point S→Point S}(c:Continuous u)(h:u=id):
    ∃p:∀x,Q.cycles x ≃ₗ[ℂ] P.cycles (u x),
    (∀{x y}(γ:Path x y){a b},Q.Travels γ a b → P.Travels (γ.map c) (p x a) (p y b)) ∧
    (∀x,Agrees (p x).symm.dualMap (Q.lattice.carrier x) (P.lattice.carrier (u x))) ∧
    (∀(U:HodgeWeights.Flag Q) x,(U x).map (p x).symm.dualMap.toLinearMap=(U (u x)).map (t.e (u x)).toLinearMap):=by
  subst u
  exact ⟨t.t,fun γ _ _ hz=>by rw [Path.map_id];exact t.transport γ hz,t.integral,fun _ _=>rfl⟩

theorem compatible:∃C:GeometricComparison.Compatible P Q (𝟙 S),MixedInverseImage.Integral C ∧
    ∀(U:HodgeWeights.Flag Q) x,BoundaryDescent.push C U x=(U (along (𝟙 S) x)).map (t.e (along (𝟙 S) x)).toLinearMap:=by
  have h:along (𝟙 S)=id:=funext fun x=>Category.comp_id x
  obtain ⟨p,hp,hg,hk⟩:=t.same (Schemes.continuous_along (𝟙 S)) h
  exact ⟨⟨p,hp⟩,hg,hk⟩

variable {l:ℕ}{k:ℕ→ℤ}(T:System Q l k)
def Transfers (U:System P l k):Prop:=
  (∀i x,U.W i x=(T.W i x).map (t.e x).toLinearMap) ∧
  (∀i x,U.G i x=(T.G i x).map (t.e x).toLinearMap)

theorem transfer {s:ℤ}(E:PerversePeriods.Realization Q s)(h:Accepted T E):
    ∃U:System P l k,t.Transfers T U ∧ ∀d(D:PerversePeriods.Realization P d),
    Accepted U D ∧ (Both U D ↔ Both T E):=by
  obtain ⟨C,hi,he⟩:=t.compatible
  have ho:Function.Surjective (Over.Hom.left (𝟙 S)):=by
    exact fun x=>⟨x,rfl⟩
  have hc (U:HodgeWeights.Flag Q):BoundaryDescent.Constant C U:=by
    intro x y hx
    rw [he,he,hx]
  have v:BoundaryDescent.Invariant C T:=⟨fun i=>hc _,fun i=>hc _⟩
  let U:=BoundaryTrace.mixed C T ho hi.rational v
  have b {d}(D:PerversePeriods.Realization P d):BoundaryTrace.Result C T D E U:=
    BoundaryTrace.result C T D E ho hi.rational v h
  have a:=(b (PerversePeriods.canonical P 0)).correspondence
  have e' {K:HodgeWeights.Flag P}{L:HodgeWeights.Flag Q}(g:BoundaryMaps.Agrees C K L)(y:Point S):
      K y=(L y).map (t.e y).toLinearMap:=by
    obtain ⟨x,rfl⟩:=BoundaryDescent.onto (𝟙 S) ho y
    exact (BoundaryDescent.push_eq C g x).symm.trans (he L x)
  exact ⟨U,⟨fun i=>e' (a.2 i),fun i=>e' (a.1 i)⟩,fun _ D=>⟨(b D).accepted,(b D).tests⟩⟩
end Comparison

end d58eq

/-!
## Excision on integral singular chains determines the comparison
-/

section d58iso

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along)
open RationalHodge (Agrees)
open MixedComparison (V)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
variable {S:Schemes.Space}[Smooth S.hom](P Q:Pair S)
open BoundaryPinching (Arrow)
variable {P Q}(a:Arrow Q.space P.space)(k:ℕ)
def Excises:=∀x,IsIso ((integral k).map (a.pair x))

section
variable {k}(h:Excises a k)
def cycles (x:Point S):Q.space.hom k x≃ₗ[ℂ]P.space.hom k x:=LinearEquiv.ofBijective
  (a.push k x) ((ConcreteCategory.isIso_iff_bijective _).mp (DeligneExcision.complex_iso _ k (h x)))

theorem coincides (x:Point S):Agrees (cycles a h x).symm.dualMap (lattice (Q.space.pair x) k) (lattice (P.space.pair x) k):=by
  intro v
  have b:=DeligneExcision.exact_lattice (a.pair x) k (h x) ((cycles a h x).symm.dualMap v)
  change (cycles a h x).dualMap ((cycles a h x).dualMap.symm v)∈_ ↔ _ at b
  rw [LinearEquiv.apply_symm_apply] at b
  exact b.symm

end
/-- The cycles are mapped by the actual geometric map. -/
def compare (hk:Q.degree=P.degree)(hi:Excises a P.degree):Comparison P Q:=by
  obtain ⟨X,Y,p,i,d,hs⟩:=Q
  change d=P.degree at hk
  subst d
  exact ⟨cycles a hi,fun γ _ _ ha=>a.travels γ _ ha,coincides a hi⟩

end d58iso

/-!
## Excision on families of separated schemes
-/

section d58exc

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along)
open RationalHodge (Agrees)
open MixedComparison (V)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
variable {S:Schemes.Space}[Smooth S.hom](P Q:Pair S)
open BoundaryPinching (Arrow Graph Hom total)
open RelativeBetti.BaseChange
open Schemes (fiberMap inclusion fiberHomeo fiber_mem)
open DeligneExcision (UniqueAway)
open Hyperdescent (Deforms)
open DeligneModification (mark)
abbrev marked (x:Point S):={z:P.space.bundle.space x|z.val∈mark P.i}

theorem closed (x:Point S):IsClosed (marked P x):=
  (Schemes.closed_embedding P.i).isClosed_range.preimage continuous_subtype_val

theorem deforms [IsSeparated P.X.hom](x:Point S):Deforms (marked P x):=by
  let _:=DeligneModification.hausdorff P.X
  let _:=IntegralChains.of_closed (inclusion P.p x)
  let _:=IntegralChains.compact (inclusion P.p x)
  let _:=(Schemes.closed_embedding (inclusion P.p x)).isEmbedding.t2Space
  let j:=fiberMap P.p x P.i
  have :IsClosedImmersion j.left:=inferInstanceAs (IsClosedImmersion (fiberMap P.p x P.i).left)
  let _:=IntegralChains.of_closed j
  let _:=IntegralChains.compact j
  have e:=(Schemes.closed_embedding j).isClosed_range
  have b:=DeligneModification.retract (Marked.deforms (fun C=>Padding.image_valid C j) (fun C=>Padding.image_valid C j) e)
  exact b.homeo (fiberHomeo P.p x) (fiber_mem P.p x P.i)

variable {P Q}(a:Arrow Q.space P.space)
structure Removes:Prop where
  closed:∀x,IsClosedMap (a.f x)
  full:∀x,marked Q x=a.f x ⁻¹' marked P x
  outside:∀x,UniqueAway (a.continuous x) (marked P x)

variable [IsSeparated P.X.hom][IsSeparated Q.X.hom]{a}
theorem Removes.excises (h:Removes a)(k:ℕ):Excises a k:=by
  intro x
  have e:IsIso ((integral k).map (a.map x)):=DeligneExcision.closed (a.continuous x) (h.closed x)
    (h.outside x) (BoundaryExcision.closed P x) (deforms P x) (deforms Q x) (h.full x) (a.maps x) k
  unfold BoundaryPinching.Arrow.pair
  rw [Functor.map_comp,Functor.map_comp]
  infer_instance

def Removes.compare (h:Removes a)(hk:Q.degree=P.degree):Comparison P Q:=BoundaryExcision.compare a hk (h.excises _)

end d58exc

end
end SharpPeriods.BoundaryExcision
