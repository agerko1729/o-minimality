module

public import PeriodPureAll.Degrees
public import PeriodDelignePunctures

@[expose] public section

/-! # Extension of arbitrary morphisms and all closed algebraic markings -/

noncomputable section
open CategoryTheory AlgebraicGeometry Function Set
open scoped Classical Topology
namespace SharpPeriods.PurePunctured
open Schemes
open PureCharts (SpaceOf Algebraic)
open DeligneMarked (Mark)
open DeligneGeometry
open scoped Schemes
variable {X U:Space}

namespace Compactification
variable (D:Compactification U) {M:Mark U} (m:M.Finite)
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve PureOpen.finite_ambient

open DeligneRelativeCup (strip)
open PureCup (P)
open DeligneCurveDegrees (trivialStructure)
open PureIntrinsic (map mark)
attribute [local instance] PureIntrinsic.proper PureIntrinsic.compact PureIntrinsic.regular PureAtlas.smooth

include D in
theorem inhabited:Nonempty U.left:=by
  have:=DelignePunctures.points (X:=D.X)
  obtain ⟨x,hx⟩:=D.Z.finite_toSet.exists_notMem
  exact ⟨origin (D.points.symm ⟨x,hx⟩)⟩

variable {V:Space} (E:Compactification V) {N:Mark V} (n:N.Finite)
    (f:U⟶V)(s:MapsTo (along f) M N)

theorem extends':∃!g:D.X⟶E.X,D.i ≫ g=f ≫ E.i:=by
  have:=D.inhabited
  have:IsProper E.X.hom:=PureIntrinsic.proper E.X
  exact DeligneProperExtension.extend D.i (f ≫ E.i)

theorem functorial (k:ℕ):
    (E.mixed n k).Maps (D.mixed m k) (RelativeBetti.pull k (DeligneMarked.arrow f s)):=by
  obtain ⟨g,u,_⟩:=D.extends' E f
  exact D.natural m E n f s g u k

theorem agrees_mixed (E:Compactification U)(k:ℕ):E.mixed m k=D.mixed m k:=by
  rcases k with _ | _ | k
  · rfl
  · obtain ⟨g,h,_⟩:=D.extends' E (𝟙 U)
    exact D.independent m E g (h.trans (Category.id_comp _))
  rfl

end Compactification
end SharpPeriods.PurePunctured
end

noncomputable section
open CategoryTheory AlgebraicGeometry Function Set
open scoped Classical Topology
namespace SharpPeriods.PurePunctured
open Schemes
open PureCharts (SpaceOf Algebraic)
open DeligneMarked (Mark)
open DeligneGeometry
open scoped Schemes
variable {X U:Space}

namespace Compactification
variable (D:Compactification U) {M:Mark U} (m:M.Finite)
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve PureOpen.finite_ambient

open DeligneRelativeCup (strip)
open PureCup (P)
open DeligneCurveDegrees (trivialStructure)
open PureIntrinsic (map mark)
attribute [local instance] PureIntrinsic.proper PureIntrinsic.compact PureIntrinsic.regular PureAtlas.smooth

def Allowed (M:Mark U):=M.Finite ∨ M=univ
variable (s:Allowed M)

include D s in
theorem all_full (k:ℕ):Hodge.Full (RelativeBetti.lattice (Cycles.Transport.pair M) k):=by
  rcases s with t|rfl
  · exact D.full t k
  have:=D.finite
  have:=D.compact
  have w:range (along (𝟙 U))=univ:=eq_univ_of_forall (fun x=>⟨x,Category.comp_id _⟩)
  have a:=RelativeBetti.IntegralChains.finite_closed (𝟙 U) k
  rw [w] at a
  exact RelativeBetti.full _ _

def relative (k:ℕ):DeligneCanonical.Mixed M k:=
  if w:M.Finite then D.mixed w k else trivialStructure (D.all_full s k)

theorem relative_finite (k:ℕ):D.relative s k=D.mixed m k:=dite_eq_left m

theorem relative_effective (k:ℕ):DeligneEffective.Effective (D.relative s k):=by
  unfold relative;split
  · exact D.effective _ _
  exact ⟨rfl,rfl⟩

theorem relative_graded (k:ℕ):DeligneGradedPolarization.All (D.relative s k):=by
  by_cases t:M.Finite
  · rw [D.relative_finite t];exact D.graded t k
  apply DeligneGradedPolarization.immediate _ (D.relative_effective s k)
  unfold relative;rw [dite_eq_right t]
  rfl

theorem whole (a:M=univ)(k:ℕ):Subsingleton (betti M k):=by
  subst M
  exact _root_.subsingleton_of_forall_eq 0 (DeligneCurveDegrees.every k)

variable {V:Space} (E:Compactification V) {N:Mark V} (t:Allowed N)
    (f:U⟶V)(u:MapsTo (along f) M N) (g:D.X⟶E.X)(h:D.i ≫ g=f ≫ E.i)

include h in
theorem relative_maps (k:ℕ):
    (E.relative t k).Maps (D.relative s k) (RelativeBetti.pull k (DeligneMarked.arrow f u)):=by
  have b:MapsTo (RelativeBetti.pull k (DeligneMarked.arrow f u)) (RelativeBetti.lattice _ k) (RelativeBetti.lattice _ k):=
    fun _ v=>RelativeBetti.integral_pull _ _ v
  by_cases a:M.Finite
  · by_cases c:N.Finite
    · rw [D.relative_finite a,E.relative_finite c]
      exact D.natural a E c f u g h k
    have:=whole (t.resolve_left c) k
    exact DeligneCurveDegrees.null _ b _ _ (fun x=>by rw [Subsingleton.elim x 0,map_zero])
  have:=whole (s.resolve_left a) k
  exact DeligneCurveDegrees.null _ b _ _ (fun _=>Subsingleton.elim _ _)

end Compactification
end SharpPeriods.PurePunctured
end

noncomputable section
open CategoryTheory AlgebraicGeometry Function Set
open scoped Classical Topology
namespace SharpPeriods.PurePunctured
open Schemes
open PureCharts (SpaceOf Algebraic)
open DeligneMarked (Mark)
open DeligneGeometry
open scoped Schemes
variable {X U:Space}

namespace Compactification
variable (D:Compactification U) {M:Mark U} (m:M.Finite)
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve PureOpen.finite_ambient

open DeligneRelativeCup (strip)
open PureCup (P)
open DeligneCurveDegrees (trivialStructure)
open PureIntrinsic (map mark)
attribute [local instance] PureIntrinsic.proper PureIntrinsic.compact PureIntrinsic.regular PureAtlas.smooth

include D in
theorem regular:SmoothOfRelativeDimension 1 U.hom:=by
  rw [←D.i.w]
  exact inferInstanceAs (SmoothOfRelativeDimension (0+1) (D.i.left ≫ D.X.hom))

include D in
theorem domain:AlgebraicGeometry.IsIntegral U.left:=by
  have:=D.inhabited
  exact isIntegral_of_isOpenImmersion D.i.left

include D in
theorem marking {Y:Space} (b:Y⟶U)[IsClosedImmersion b.left]:Allowed (range (along b)):=by
  have:=D.domain
  have:=D.regular
  have:=D.compact
  exact DelignePunctures.mark b

variable {V:Space} (E:Compactification V) {N:Mark V} (s:Allowed M) (t:Allowed N)
    (f:U⟶V)(u:MapsTo (along f) M N)

theorem all_maps (k:ℕ):
    (E.relative t k).Maps (D.relative s k) (RelativeBetti.pull k (DeligneMarked.arrow f u)):=by
  obtain ⟨g,h,_⟩:=D.extends' E f
  exact D.relative_maps s E t f u g h k

theorem relative_independent (E:Compactification U) (k:ℕ):E.relative s k=D.relative s k:=by
  unfold relative
  split
  · exact D.agrees_mixed _ E k
  rfl

end Compactification
end SharpPeriods.PurePunctured
