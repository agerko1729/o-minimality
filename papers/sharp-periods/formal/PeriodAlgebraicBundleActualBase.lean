module

public import PeriodAlgebraicBundleActualChange

@[expose] public section

/-! # Matching a class on the original family with a period on the pulled-back family -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualBase
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology
variable {X Y S T:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left] (k:ℕ) [Smooth T.hom] [CompactSpace T.left]
    (u:T⟶S) (g:RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ p u) (pullMap p u i)))

def family : Pair T :=
  let B := Hypercover.FiniteSpace.fiber (X:=⟨X⟩) (Y:=⟨T⟩) (Z:=⟨S⟩) p u
  { X:=pull p u,Y:=pull (i≫p) u,finite:=B.finite,compact:=B.compact,p:=pr₂ p u,i:=pullMap p u i,degree:=k,stable:=g }
local instance loc [LocallyOfFiniteType p.left] : LocallyOfFiniteType (family p i k u g).p.left :=
  inferInstanceAs (LocallyOfFiniteType (pr₂ p u).left)
local instance sep [IsSeparated p.left] : IsSeparated (family p i k u g).p.left := inferInstanceAs (IsSeparated (pr₂ p u).left)
variable {p i k u g}
variable [LocallyOfFiniteType p.left] [IsSeparated p.left] (D:Image (family p i k u g))
    {V:S.left.Opens} {W:T.left.Opens} (z:LocalClass.Section p i k V)

def Matches (s:Γ(D.M,W)) := ∀ x,origin x∈W → ∀b:betti (pr₂ p u) (pullMap p u i) x k,
    D.period s x b=values z (along u x) (rebase p i k u x b)
theorem unique {s t:Γ(D.M,W)} (h:Matches D z s) (e:Matches D z t) : s=t := by
  apply RationalMorphism.separates
  intro x hx b
  obtain ⟨v,rfl⟩ := (D.dual x).surjective b
  rw [D.eval,D.eval]
  exact (h x hx v).trans (e x hx v).symm
theorem cut {O:T.left.Opens} {s:Γ(D.M,W)} (h:Matches D z s) (e:O≤W) :
    Matches D z (AlgebraicBundle.Stalk.cut D.M e s) := by
  intro x hx b
  change (family p i k u g).cycles x at b
  rw [← D.eval,(D.dual x b).restrict e hx,D.eval]
  exact h x (e hx) b

end SharpPeriods.AlgebraicBundleActualBase


end

/-! ## An original class as an algebraic section on a smooth Betti stratum -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualBase
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology
variable {X Y S T:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left] (k:ℕ) [Smooth T.hom] [CompactSpace T.left]
    (u:T⟶S) (g:RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ p u) (pullMap p u i)))
variable {p i k u g}
attribute [local instance] loc sep
variable [LocallyOfFiniteType p.left] [IsSeparated p.left] (D:Image (family p i k u g))
    {V:S.left.Opens} {W:T.left.Opens} (z:LocalClass.Section p i k V)

variable (e:W≤u.left ⁻¹ᵁ V) (a:Representative p i k) {B:Patch T} [IsOpenImmersion B.enter.left]
    {f:a.patch.ring→ₐ[ℂ]B.ring} (h:Adapted p i u a.patch B f) (hr:RegularSingular D.F)
open AlgebraicBundleActualChange (restrict)
theorem localizes (hz:Presents z a) :
    Matches D z ((AlgebraicBundleClasses.realizes D hr).apply (restrict a h).asSection) := by
  intro x hx b
  exact ((AlgebraicBundleClasses.realizes D hr).evaluates (restrict a h).asSection x hx b).trans
    (AlgebraicBundleActualChange.periods a h z hz x hx b)

include e hr in
theorem neighborhood (x:W) : ∃ (U:T.left.Opens),x.val∈U ∧ U≤W ∧ ∃s:Γ(D.M,U),Matches D z s := by
  obtain ⟨a,ha,B,hB,f,r,hx,hi⟩ := AlgebraicBundleActualChange.around z e x.val x.prop
  exact ⟨_,hx,hi,_,localizes D z a r hr ha⟩

include e hr in
theorem realizes : ∃!s:Γ(D.M,W), Matches D z s := by
  choose U hu j w hw using neighborhood D z e hr
  have hc : D.M.presheaf.IsCompatible U w := fun x y =>
    unique D z (cut D z (hw x) inf_le_left) (cut D z (hw y) inf_le_right)
  obtain ⟨t,he,_⟩ := (RationalMorphism.sheaf D.M).existsUnique_gluing' U W (fun x=>homOfLE (j x))
    (RationalMorphism.covers U hu) w hc
  have ht : Matches D z t := by
    intro x hx b
    change (family p i k u g).cycles x at b
    let y:W := ⟨origin x,hx⟩
    have eq : AlgebraicBundle.Stalk.cut D.M (j y) t=w y := he y
    rw [←D.eval,←(D.dual x b).restrict (j y) (hu y),eq,D.eval]
    exact hw y x (hu y) b
  exact ⟨t,ht,fun _ hs=>unique D z hs ht⟩

def extend : Γ(D.M,W) := (realizes D z e hr).choose
theorem evaluates : Matches D z (extend D z e hr) := (realizes D z e hr).choose_spec.1
theorem reads (hz:Presents z a) (j:(restrict a h).openSet≤W) :
    AlgebraicBundle.Stalk.cut D.M j (extend D z e hr) =
      (AlgebraicBundleClasses.realizes D hr).apply (restrict a h).asSection :=
  unique D z (cut D z (evaluates D z e hr) j) (localizes D z a h hr hz)

end SharpPeriods.AlgebraicBundleActualBase


end

/-! ## Restricting every original completed class to one frontier partition -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualBase
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology
variable {X Y S T:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left] (k:ℕ) [Smooth T.hom] [CompactSpace T.left]
    (u:T⟶S) (g:RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ p u) (pullMap p u i)))

open RelativeBetti.Geometric (Supports Partition)
variable [LocallyOfFiniteType p.left] [IsSeparated p.left]
def Compares := ∀(D:Image (family p i k u g)), RegularSingular D.F →
   ∀ (V:S.left.Opens) (W:T.left.Opens), W≤u.left ⁻¹ᵁ V → ∀z:LocalClass.Section p i k V,
    ∃!s:Γ(D.M,W), Matches D z s
theorem compares : Compares p i k u g := fun D h _ _ e z=>realizes D z e h
def On (R:Set S.left) := ∀(T:Space) [Smooth T.hom] [CompactSpace T.left]
  (u:T⟶S), range u.left⊆R → ∃g:RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ p u) (pullMap p u i)),
    ∀k, (∀d:ℤ,∃ D:Image (family p i k u g), D.shift=d ∧ RegularSingular D.F ∧ WeylKatz.Bundle.Global D.F) ∧
        Compares p i k u g
theorem supported {R:Set S.left} (h:Supports p i R) : On p i R := by
  intro T _ _ u a
  let g := (RelativeBetti.Local.invariant _ _ (h.restricted p i u a)).stable
  refine ⟨g,fun k=>⟨?_,compares p i k u g⟩⟩
  intro d
  let P := family p i k u g
  exact ⟨_,GeometricGlobal.shift P d,GeometricGlobal.regular P d,GeometricGlobal.arithmetic P d⟩
def Stratified := ∃U:Partition S univ,∀T∈U.pieces, Supports p i T.support ∧ On p i T.support
theorem all : Stratified p i := by
  obtain ⟨D,hD⟩ := RelativeBetti.Geometric.partition ⊤ (RelativeBetti.Geometric.selectable p i)
  exact ⟨D,fun T hT=>⟨hD T hT,supported p i (hD T hT)⟩⟩

end SharpPeriods.AlgebraicBundleActualBase


end

/-! ## No smoothness, properness or stability assumption on the original family -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualBase
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology

structure Claims : Prop where
  base : ∀{X Y S T:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left] (k:ℕ) [Smooth T.hom] [CompactSpace T.left]
    (u:T⟶S) (g:RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ p u) (pullMap p u i)))
    [LocallyOfFiniteType p.left] [IsSeparated p.left], Compares p i k u g
  strata : ∀{X Y S:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left] [LocallyOfFiniteType p.left] [IsSeparated p.left],Stratified p i
theorem verified : Claims where
  base := @compares
  strata := @all

end SharpPeriods.AlgebraicBundleActualBase
