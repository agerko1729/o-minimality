module

public import PeriodAlgebraicBundleSupport

@[expose] public section

/-! # Extension of frames along a principal localization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRestrictionBasis

open AlgebraicBundleCompleted AlgebraicBundleEnvelope AlgebraicPairs
attribute [local instance] AlgebraicBundleCompleted.scalars
variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] {m : ℕ} {A : Covering m K} {B : Covering m L}
    {a : K} [IsLocalization.Away a L]
    {u : RelativeBase.Arrow (AlgebraicBundleCut.Open.base L) A B} {k : ℕ}
    (e : Localized L a u k) {r : ℕ} {v : Fin r→H A k}
include e
theorem frames (h : Basis A k v) : Basis B k (u.induced k ∘ v) := e.frame h
theorem bases {b : K} (h : AlgebraicBundleCut.Open.Supports (action A k) v b)
    (hb : IsUnit (algebraMap K L b)) : Basis B k (u.induced k ∘ v) := e.basis h hb

end SharpPeriods.AlgebraicBundleRestrictionBasis


end

/-! ## A fiber frame for the intrinsic completed classes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRestrictionBasis
open AlgebraicBundleCompleted AlgebraicBundleEnvelope AlgebraicBundleSheet
open AlgebraicBundleCech (rings Plain)
open AlgebraicPairs Cech Embeddings
open AlgebraicBundleBase (Morphism)
open scoped AffineRings
attribute [local instance] AlgebraicBundleCompleted.scalars
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    {A : Covering m K} [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    (P : Generators A) (h : Plain A) (u : Pt K) (k : ℕ) {r : ℕ} (v : Fin r→P.H k)
structure Special where
  B : Covering m ℂ
  plain : Plain B
  Q : Generators B
  pieces : Piecewise Q
  map : Morphism u (rings A) (rings B).abs
  cartesian : map.Cartesian
  basis : Fin r → Q.H k
  free : Basis Q.ambient k basis
  over_ : ∀i, read Q plain k (basis i)=map.coho k (read P h k (v i))
variable [IsNoetherianRing K] (s : Piecewise P)
include s in
theorem first (hp : SpecializationEtale.Principal u) (hv : Basis P.ambient k v) : Nonempty (Special P h u k v) := by
  let _ := u.toRingHom.toAlgebra
  have : IsScalarTower ℂ K ℂ := .of_algebraMap_eq fun x => (u.commutes x).symm
  obtain ⟨a,ha⟩ := hp
  let B := terms ℂ A
  let f : Morphism u (rings A) (rings B).abs := tensorMap ℂ A
  let Q := extend ℂ P
  let g := xmap ℂ P h
  have e := degree ℂ P h a s k
  exact ⟨⟨B,fun _=>rfl,Q,persists ℂ P h s,f,AlgebraicBundleBase.cartesian ℂ (rings A),
    g.induced k ∘ v,frames e hv,fun i => agrees ℂ P h k (v i)⟩⟩

end SharpPeriods.AlgebraicBundleRestrictionBasis


end

/-! ## Successive regular restrictions to a complex point -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRestrictionBasis
open AlgebraicBundleCompleted AlgebraicBundleEnvelope AlgebraicBundleSheet
open AlgebraicBundleCech (rings Plain)
open AlgebraicPairs Cech Embeddings
open AlgebraicBundleBase (Morphism)
open scoped AffineRings
attribute [local instance] AlgebraicBundleCompleted.scalars
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    {A : Covering m K} [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    (P : Generators A) (h : Plain A) (u : Pt K) (k : ℕ) {r : ℕ} (v : Fin r→P.H k)
open AlgebraicBundleCut (cut)
variable (s : Piecewise P)
include s in
theorem sequence {n : ℕ} (t : SpecializationEtale.Sequence u n)
    (w : Free P.ambient) (b : Basis P.ambient k v) : Nonempty (Special P h u k v) := by
  induction t with
  | @principal R _ _ _ z he =>
    have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
    exact first _ _ _ _ _ s he b
  | @slice R _ _ _ a _ _ hg y _ _ ih =>
    have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
    let L := cut a
    let Q := extend L P
    let f := xmap L P h
    let g := tensorMap L A
    have p := slice P h hg
    obtain ⟨t⟩ := ih (P:=Q) (fun _=>rfl) (f.induced k ∘ v) (persists L P h s) (p.free w) (p.basis w b)
    refine ⟨⟨t.B,t.plain,t.Q,t.pieces,g.comp t.map,(AlgebraicBundleBase.cartesian _ _).comp t.cartesian,
      t.basis,t.free,fun i => ?_⟩⟩
    exact (t.over_ i).trans ((congrArg (t.map.coho k) (agrees L P h k (v i))).trans (g.homology t.map k (read P h k (v i))).symm)
include s in
theorem restrict_ [Algebra.Smooth ℂ K] {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
    (w : Free P.ambient) (b : Basis P.ambient k v) : Nonempty (Special P h u k v) := by
  have : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing ℂ K
  have c := AffineArithmetic.coordinates D
  let t := SpecializationEtale.Frame.ofDual D.x D.component (by intro i j;convert c.dual i j) c.span
  exact sequence P h u k v s (SpecializationEtale.sequence (k:=ℂ) t u) w b

end SharpPeriods.AlgebraicBundleRestrictionBasis


end

/-! ## Generic freeness on a single principal open -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRestrictionBasis
open AlgebraicBundleCompleted AlgebraicBundleEnvelope AlgebraicBundleSheet
open AlgebraicBundleCech (rings Plain)
open AlgebraicPairs Cech Embeddings
open AlgebraicBundleBase (Morphism)
open scoped AffineRings
attribute [local instance] AlgebraicBundleCompleted.scalars
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    {A : Covering m K} [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    (P : Generators A) (h : Plain A) (u : Pt K) (k : ℕ) {r : ℕ} (v : Fin r→P.H k)
variable [Algebra.Smooth ℂ K] [IsDomain K] {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
include D in
theorem generic (s : Piecewise P) :
    ∃ (a : K) (r : ℕ) (v : Fin r → P.H k),a≠0 ∧ ∀ b,a∣b →
    let L := _root_.Localization.Away b
    Free (extend L P).ambient ∧ Basis (extend L P).ambient k ((xmap L P h).induced k ∘ v) := by
  have : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing ℂ K
  have z := initial P D s
  obtain ⟨a,M,w,ha,hw⟩ := (whole P.ambient).basis z
  obtain ⟨p,N,v,hp,hv⟩ := bounded P.ambient k z
  refine ⟨a*p,N,v,mul_ne_zero ha hp,fun b hb => ?_⟩
  let L := _root_.Localization.Away b
  have h1 := IsLocalization.Away.isUnit_of_dvd (S:=L) b ((dvd_mul_right a p).trans hb)
  have h2 := IsLocalization.Away.isUnit_of_dvd (S:=L) b ((dvd_mul_left p a).trans hb)
  exact ⟨⟨M,_,(all L P h b s).basis hw h1⟩,bases (degree L P h b s k) hv h2⟩

end SharpPeriods.AlgebraicBundleRestrictionBasis


end

/-! ## The specialized frame is dual to a basis of Betti cycles -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRestrictionBasis
open AlgebraicBundleCompleted AlgebraicBundleEnvelope AlgebraicBundleSheet
open AlgebraicBundleCech (rings Plain)
open AlgebraicPairs Cech Embeddings
open AlgebraicBundleBase (Morphism)
open scoped AffineRings
attribute [local instance] AlgebraicBundleCompleted.scalars
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    {A : Covering m K} [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    (P : Generators A) (h : Plain A) (u : Pt K) (k : ℕ) {r : ℕ} (v : Fin r→P.H k)
open AlgebraicBundlePeriod (period)
abbrev Cycle := ((rings A).bundle.fiber u).Betti k
variable (E : (rings A).Presentation)
def row [Algebra.FiniteType ℂ K] : Cycle (A:=A) u k →ₗ[ℂ] (Fin r → ℂ) :=
  LinearMap.pi fun i => period (rings A) E u k (read P h k (v i))
theorem complexAction {G : Diagram.Shape} (S : AlgebraicBundleDiagram.Rings ℂ G) (i : ℕ)
    (b : ℂ) (x : S.H i) : AlgebraicBundleBase.restricted S i b x = b • x :=
  DFunLike.congr_fun ((AlgebraicBundleBase.restricted S i).commutes b) x
section
attribute [local instance] AlgebraicBundleOrdinary.scalars
theorem scale (b : K) (w : P.H k) :
    read P h k (b • w) = AlgebraicBundleBase.restricted (rings A) k b (read P h k w) :=
  map_smul ((AlgebraicBundleOrdinary.map A h k).comp (P.π.induced k)) b w
end
namespace Special
variable {P h u k v} (s : Special P h u k v)
abbrev T := rings s.B
def presentation : s.T.Presentation := fun i => by
  have : Algebra.FiniteType ℂ (s.B.ring i) := Algebra.FiniteType.of_surjective (s.Q.projection i) (s.Q.surjective i)
  exact AffineRings.affine (s.B.ring i)
abbrev order : s.T.space.Betti k ≃ₗ[ℂ] Cycle (A:=A) u k :=
  LinearEquiv.ofBijective (s.map.place.betti k) ((s.cartesian.place).betti k)
def restrict : s.Q.H k →ₗ[ℂ] s.T.abs.H k where
  toFun := read s.Q s.plain k
  map_add' a b := by
    let f := AlgebraicBundleOrdinary.map s.B s.plain k
    exact (congrArg f (map_add (s.Q.π.induced k) a b)).trans (map_add f _ _)
  map_smul' b x := by
    exact (scale s.Q s.plain k b x).trans
      (complexAction s.T k b _)
include s in
theorem bijective [Algebra.FiniteType ℂ K] : Bijective (row P h u k v E) := by
  let f := AlgebraicBundleCut.combo (action s.Q.ambient k) s.basis
  let g := (s.T.pair s.presentation k).comp s.restrict
  let a := s.order.symm.toLinearMap.dualMap
  apply AlgebraicBundleCut.dot _ (a.comp (g.comp f))
  · intro i y
    obtain ⟨x,rfl⟩ := s.order.surjective y
    change s.T.pair _ k (s.restrict (f (Pi.single i 1))) (s.order.symm (s.order x)) = _
    rw [s.order.symm_apply_apply,show f _=s.basis i from AlgebraicBundleCut.combo_single _ _ i]
    change s.T.pair _ k (read s.Q s.plain k (s.basis i)) x = _
    rw [s.over_]
    exact (AlgebraicBundlePeriod.value (rings A) E s.presentation s.map k _ _).symm
  exact (LinearMap.dualMap_bijective_iff.mpr s.order.symm.bijective).comp
    ((AlgebraicBundleSupport.pairing s.Q s.plain k s.presentation s.pieces).comp s.free)
end Special

end SharpPeriods.AlgebraicBundleRestrictionBasis


end

/-! ## Generic presentation and fiberwise bijectivity of the period rows -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRestrictionBasis

open AlgebraicBundleEnvelope AlgebraicBundleCompleted AlgebraicBundleSheet AlgebraicBundleCech
def Claims : Prop := ∀ {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K] {m n : ℕ}
    {A : AlgebraicPairs.Covering m K} [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
    (P : Embeddings.Generators A) (h : Plain A) (_D : Coframe.Coordinates ℂ K (Fin n)) (k : ℕ),
    Piecewise P →
    (∀(r : ℕ) (v : Fin r→P.H k), Free P.ambient → Basis P.ambient k v →
      ∀ (E : (rings A).Presentation) (x : Pt K),Bijective (row P h x k v E)) ∧
    (IsDomain K → ∃ (a : K) (r : ℕ) (v : Fin r → P.H k),a≠0 ∧ ∀ b,a∣b →
      let L := _root_.Localization.Away b
      Free (extend L P).ambient ∧ Basis (extend L P).ambient k ((xmap L P h).induced k ∘ v))
theorem verified : Claims := by
  intro K _ _ _ m n A _ _ P h D k s
  refine ⟨fun _ v w hv E x => ?_,fun e => ?_⟩
  · obtain ⟨t⟩ := restrict_ P h x k v s D w hv
    exact t.bijective E
  have := e
  exact generic P h k D s

end SharpPeriods.AlgebraicBundleRestrictionBasis
