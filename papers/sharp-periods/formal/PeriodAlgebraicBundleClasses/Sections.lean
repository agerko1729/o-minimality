module

public import PeriodAlgebraicBundleCech

@[expose] public section

/-! # Transporting a graded diagram class into a geometric chart -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleClasses
open CategoryTheory AlgebraicGeometry Filter
open AlgebraicBundle AlgebraicBundleOrigin AlgebraicBundleSheet AlgebraicBundleDiagram
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
    (D : GeometricPeriods.Image P) (C : Chart D.M)
abbrev base := place C (AlgHom.id ℂ C.ring)
theorem read (x : Pt C.ring) (t : C.ring) : Op.value C.U t (base D C x) = x t := by
  change Op.value C.U t (Op.point C.U x) = _
  rw [Op.value,dite_eq_left (Op.mem _ _),Op.char_point]

variable {G : Diagram.Shape} (T : Rings C.ring G) (E : T.Presentation)
    (L : GeometricDiagram.Link T P.degree P.p P.i (base D C) univ)
def Agrees (w : T.H P.degree) (u : C.sections) :=
  ∀ x b,D.period u (base D C x) (L.homology x b) = AlgebraicBundlePeriod.period T E x P.degree w b

theorem chart (hD : RegularSingular D.F) (hs : AlgebraicBundleApproach.Surjects T)
    (w : T.H P.degree) (he : Eligible T w) : ∃ u,Agrees D C T E L w u := by
  let H := bond D C (AlgHom.id ℂ _) L
  obtain ⟨a,ha,_⟩ := H.extend hD (AffineArithmetic.coframe C.coordinates) E w he hs
  refine ⟨∑ i,a i • C.frame i,fun x b => ?_⟩
  let y := base D C x
  let c := D.dual y (L.homology x b)
  rw [← D.eval]
  change c.eval _ = _
  rw [c.linear C.U (enters _ _ x)]
  exact (Finset.sum_congr rfl fun i _ => congrArg (· * c.eval (C.frame i))
    (read D C x (a i))).trans (ha x b)
end SharpPeriods.AlgebraicBundleClasses


end

/-! ## Algebraic classes over affine connection charts -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleClasses
open CategoryTheory AlgebraicGeometry Filter
open AlgebraicBundle AlgebraicBundleOrigin AlgebraicBundleSheet AlgebraicBundleDiagram
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
    (D : GeometricPeriods.Image P) (C : Chart D.M)
open LocalPeriods
theorem nonempty {x : S.left} (hx : x∈C.U.val) : Nontrivial C.ring := by
  obtain ⟨p,_⟩ := C.U.property.range_fromSpec.superset hx
  exact PrimeSpectrum.nontrivial (R := C.ring) p
theorem onto {x : Schemes.Point S} (hx : Schemes.origin x∈C.U.val) : ∃y,base D C y=x :=
  ⟨Op.char C.U hx,Op.point_char _ hx⟩

variable [Nontrivial C.ring]
abbrev test : Patch S where
  ring := C.ring
  enter := (Op.chart C.U).enter
instance : IsOpenImmersion (test D C).enter.left := (Op.chart C.U).opened
theorem range_eq : range (test D C).enter.left = (C.U.val : Set S.left) := C.U.property.range_fromSpec

open AlgebraicBundleCech
variable (A : Atlas P.p P.i (test D C)) (z : A.Classes P.degree)
abbrev source : GeometricDiagram.Link (terms A) P.degree P.p P.i (base D C) univ := patch A P.degree
def Computes (v : C.sections) := ∀x : Pt C.ring,∀b : P.cycles (base D C x),
  D.period v (base D C x) b = A.value z (Schemes.specMap x) b
theorem atlas (hD : RegularSingular D.F) (he : Eligible (terms A) (class_ A z)) : ∃ v,Computes D C A z v := by
  obtain ⟨v,hv⟩ := chart D C _ (layout A) (source D C A) hD (paths A (stable P)) (class_ A z) he
  refine ⟨v,fun x b => ?_⟩
  obtain ⟨a,rfl⟩ := ((source D C A).homology x).surjective b
  exact (hv x a).trans (AlgebraicBundleCech.value A z x a).symm
end SharpPeriods.AlgebraicBundleClasses


end

/-! ## Finding chartwise algebraic representatives of intrinsic germs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleClasses
open CategoryTheory AlgebraicGeometry Filter
open AlgebraicBundle AlgebraicBundleOrigin AlgebraicBundleSheet AlgebraicBundleDiagram
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
    (D : GeometricPeriods.Image P) (C : Chart D.M)
open LocalPeriods.LocalClass
variable [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left]
    {V W : S.left.Opens} (z : Section P.p P.i P.degree V)

def Matches (t : Γ(D.M,W)) :=
  ∀ x,Schemes.origin x∈W → ∀ b : P.cycles x,D.period t x b=values z x b

theorem unique {s t : Γ(D.M,W)} (hs : Matches D z s) (ht : Matches D z t) : s=t := by
  apply RationalMorphism.separates
  intro x hx b
  obtain ⟨a,rfl⟩ := (D.dual x).surjective b
  rw [D.eval,D.eval,hs x hx,ht x hx]

theorem neighborhood (hD : RegularSingular D.F) (hr : ∀m,Resolved (Cech.shape m)) (y : V) :
    ∃ (T : S.left.Opens),y.val∈T ∧ T≤V ∧ ∃s : Γ(D.M,T),Matches D z s := by
  obtain ⟨a,ha,hv,he⟩ := LocalPeriods.LocalClass.neighborhood z y
  obtain ⟨T,hT,hTa⟩ := shrink D.M a.openSet y.val ha
  have : Nontrivial T.ring := nonempty D T hT
  let U := test D T
  have hU : range U.enter.left ⊆ a.domain := (range_eq D T).subset.trans hTa
  let g := U.submap a.patch hU
  let F := AffineRings.affine U.ring
  let b := a.restrict g F
  have hb : Presents z b := ⟨fun _ hx => hv (hU hx),fun x hx =>
    (he x (hU hx)).trans (Representative.step (.patch a g F) (hU hx) hx)⟩
  obtain ⟨s,hs⟩ := atlas D T b.chart b.z hD (resolved _ _ (hr _))
  refine ⟨T.U.val,hT,hTa.trans hv,s,fun x hx => ?_⟩
  obtain ⟨t,rfl⟩ := onto D T hx
  intro d
  exact (hs t d).trans (DFunLike.congr_fun (LocalPeriods.LocalClass.value z hb (Schemes.specMap t)) d).symm
end SharpPeriods.AlgebraicBundleClasses


end

/-! ## Uniqueness and gluing on arbitrary Zariski opens -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleClasses
open CategoryTheory AlgebraicGeometry Filter
open AlgebraicBundle AlgebraicBundleOrigin AlgebraicBundleSheet AlgebraicBundleDiagram
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
    (D : GeometricPeriods.Image P) (C : Chart D.M)
open LocalPeriods.LocalClass
variable [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left]
    {V W : S.left.Opens} (z : Section P.p P.i P.degree V)

theorem cut {T : S.left.Opens} {t : Γ(D.M,W)} (h : Matches D z t) (i : T≤W) :
    Matches D z (Stalk.cut D.M i t) := by
  intro x hx b
  rw [← D.eval,(D.dual x b).restrict i hx,D.eval,h x (i hx)]

theorem gluing (h : ∀y : V,∃(T : S.left.Opens),y.val∈T ∧ T≤V ∧ ∃s : Γ(D.M,T),Matches D z s) :
    ∃! s : Γ(D.M,V),Matches D z s := by
  choose T ht i w hw using h
  have hc : D.M.presheaf.IsCompatible T w := fun x y =>
    unique D z (cut D z (hw x) inf_le_left) (cut D z (hw y) inf_le_right)
  obtain ⟨t,he,_⟩ := (RationalMorphism.sheaf D.M).existsUnique_gluing' T V (fun x => homOfLE (i x))
    (RationalMorphism.covers T ht) w hc
  have h' : Matches D z t := by
    intro x hx a
    let y : V := ⟨Schemes.origin x,hx⟩
    have eq : Stalk.cut D.M (i y) t = w y := he y
    rw [← D.eval,← (D.dual x a).restrict (i y) (ht y),eq,D.eval,hw y x (ht y)]
  exact ⟨t,h',fun _ hs => unique D z hs h'⟩

theorem global (hD : RegularSingular D.F) (hr : ∀m,Resolved (Cech.shape m)) :
    ∃! s : Γ(D.M,V), Matches D z s := gluing D z (neighborhood D z hD hr)

end SharpPeriods.AlgebraicBundleClasses
