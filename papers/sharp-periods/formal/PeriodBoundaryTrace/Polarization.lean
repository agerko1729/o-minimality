module

public import PeriodBoundaryTrace.Source

@[expose] public section

/-!
# Local constancy, rationality and the graded system
-/

namespace SharpPeriods.BoundaryTrace

open Set Function Filter Topology CategoryTheory AlgebraicGeometry GeometricPeriods Hodge.Decomposition

set_option autoImplicit false

noncomputable section

/-!
## The sum over the nonempty fiber of the covering
-/

section d38average

open scoped Classical Schemes
open HodgeWeights (Flag)
open Schemes (along Point)
open MixedInverseImage (base pull)
open MixedFlags (System betti Accepted)
open BoundaryMaps (Agrees Matches)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{f:X⟶Y}{P:Pair Y}{Q:Pair X}
  {l:ℕ}{k:ℕ→ℤ}(C:GeometricComparison.Compatible P Q f)
  (W:Fin (l+1)→Flag P)(G:ℤ→Flag P)(S:System Q l k)
variable {C W G S}(h:Matching C W G S)
variable (hs:Surjective (along f))(hc:BoundaryCover.Covering (along f))(y:Point Y)(i:Fin l)
local notation "F" => BoundaryCover.Fiber (along f)
local notation "D" => betti W G S.a
local notation "U" => betti S.W S.G S.a
namespace Matching

include h hs in
theorem rational_down (j:Fin (l+1)):HodgeWeights.Rational (W j):=
  BoundaryDescent.rational C (h.weights j) hs h.rational (fun x=>S.rational.rational x j)

def family (x:F y):=h.source (show along f x.val=y from x.prop) i

include hs in
theorem same : Same (h.family y i):=by
  have e (x t:F y):(h.family y i x).conjugate=(h.family y i t).conjugate:=by
    have eqn:Submodule.span ℂ (elements W y i)=⊤:=by
      unfold elements RationalHodge.graded
      rw [←Submodule.map_span,h.rational_down hs i.succ y,Submodule.map_top,Submodule.range_mkQ]
    apply LinearMap.ext
    intro v
    apply LinearMap.eqOn_span (s:=elements W y i)
    · exact fun u hu=>(h.fixes x.prop i u hu).trans (h.fixes t.prop i u hu).symm
    · exact eqn.ge (Submodule.mem_top)
  refine ⟨e,fun x t=>determined _ _ (e x t) fun j hj=>?_⟩
  ext u
  obtain ⟨v,rfl⟩:=((D).low y i).mkQ_surjective u
  exact (h.source_tail x.prop i j hj v).symm.trans (h.source_tail t.prop i j hj v)

omit [Smooth X.hom] [Smooth Y.hom] in
include hs in
theorem inhabited_fiber : Nonempty (F y):=by obtain ⟨x,e⟩:=hs y;exact ⟨⟨x,e⟩⟩

def combined : HodgeStructure ((D).grade y i) (S.n i):=
  letI:=BoundaryCover.enumeration hc.finite y
  letI:=inhabited_fiber hs y
  summed (h.family y i) (h.same hs y i)

theorem induced (j:ℕ)(hj:j≤S.n i+1)(v:(D).high y i):
    v.val∈(D).H y i j ↔ ((D).low y i).mkQ v∈(h.combined hs hc y i).pure.tail j:=by
  let _:=inhabited_fiber hs y
  exact h.source_tail (first:F y).prop i j hj v

theorem pairing (a b:∀u,MixedComparison.V P u):
    (h.combined hs hc y i).B ((h.combined hs hc y i).conjugate ((D).cls y i (a y))) ((D).cls y i (b y))=
      BoundaryCover.trace hc.finite (value (S:=S) (C:=C) i a b) y:=by
  let _:=BoundaryCover.enumeration hc.finite y
  let _:=inhabited_fiber hs y
  exact (paired _ _ _ _).trans (Finset.sum_congr rfl fun x _=>h.relates x.prop i a b)

end Matching

end d38average

/-!
## Local constancy, rationality and the graded system
-/

section d38graded

open scoped Classical Schemes
open HodgeWeights (Flag)
open Schemes (along Point)
open MixedInverseImage (base pull)
open MixedFlags (System betti Accepted)
open BoundaryMaps (Agrees Matches)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{f:X⟶Y}{P:Pair Y}{Q:Pair X}
  {l:ℕ}{k:ℕ→ℤ}(C:GeometricComparison.Compatible P Q f)
  (W:Fin (l+1)→Flag P)(G:ℤ→Flag P)(S:System Q l k)
variable {C W G S}(h:Matching C W G S)
variable (hs:Surjective (along f))(hc:BoundaryCover.Covering (along f))(y:Point Y)(i:Fin l)
local notation "F" => BoundaryCover.Fiber (along f)
local notation "D" => betti W G S.a
local notation "U" => betti S.W S.G S.a
namespace Matching

variable (a b:∀u,MixedComparison.V P u)

theorem flat (ha:a∈P.germs y)(hb:b∈P.germs y)(pa:a y∈(D).high y i)(pb:b y∈(D).high y i):
    ∀ᶠz in 𝓝 y,(h.combined hs hc z i).B ((h.combined hs hc z i).conjugate ((D).cls z i (a z))) ((D).cls z i (b z))=
      (h.combined hs hc y i).B ((h.combined hs hc y i).conjugate ((D).cls y i (a y))) ((D).cls y i (b y)):=by
  simp only [pairing]
  apply BoundaryCover.locally hc
  rintro x rfl
  exact S.graded.flat i x (pull C a) (MixedInverseImage.pull_germ C a ha) (pull C b)
    (MixedInverseImage.pull_germ C b hb) ((h.weight rfl i.succ _).mpr pa) ((h.weight rfl i.succ _).mpr pb)

def graded:(D).Polarization S.n where
  first y:=by
    obtain ⟨x,rfl⟩:=hs y
    have e:S.W 0 x=⊥:=S.graded.first x
    apply le_bot_iff.mp
    intro v hv
    have he: (base C x).symm v∈S.W 0 x:=(h.weight rfl 0 v).mpr hv
    rw [e,Submodule.mem_bot] at he
    exact (base C x).symm.map_eq_zero_iff.mp he
  last y:=by
    obtain ⟨x,rfl⟩:=hs y
    have e:S.W (Fin.last l) x=⊤:=S.graded.last x
    exact top_unique fun v _=>(h.weight rfl (Fin.last l) v).mp (by rw [e];trivial)
  H:=h.combined hs hc
  induced:=h.induced hs hc
  flat:=fun j x u hu v hv p q=>h.flat hs hc x j u v hu hv p q

theorem arithmetic : RationalHodge.RationalData ⟨D,h.graded hs hc⟩ where
  rational y j:=h.rational_down hs j y
  conjugation y j v hv:=by
    let _:=inhabited_fiber hs y
    exact h.fixes (first:F y).prop j v hv
  values y j v hv w hw:=by
    let _:=BoundaryCover.enumeration hc.finite y
    let _:=inhabited_fiber hs y
    choose c eqn using fun x:F y=>h.values x.prop j v hv w hw
    refine ⟨∑x,c x,?_⟩
    rw [Rat.cast_sum]
    exact (form (h.family y j) (h.same hs y j) v w).trans (Finset.sum_congr rfl fun x _=>eqn x)

def system : System P l k where
  W:=W
  G:=G
  a:=S.a
  n:=S.n
  index:=S.index
  increasing:=S.increasing
  graded:=h.graded hs hc
  rational:=h.arithmetic hs hc

end Matching

end d38graded

end
end SharpPeriods.BoundaryTrace
