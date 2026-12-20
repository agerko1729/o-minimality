module

public import PeriodAlgebraicBundleSheaf.Restriction

@[expose] public section

/-! # The covariant derivative of an arbitrary intrinsic germ -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheaf
open CategoryTheory AlgebraicGeometry LocalPeriods LocalPeriods.LocalClass AlgebraicBundle
open scoped Topology Schemes AlgebraicGeometry
open AlgebraicBundleAction (Vec)
open FormalConnection (Related)
variable {S X Y : Schemes.Space} {p : X ⟶ S} {f : Y ⟶ X}
open LocalClass.Site (res)
variable [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] {k : ℕ}
attribute [local irreducible] Schemes.Regions.covering Embeddings.generators FormalConnection.scheme
  LocalClass.Site.res LocalClass.Site.atPoint
variable [LocallyOfFiniteType S.hom] [QuasiCompact p.left]
  {U V : Op S} (d : Site.Derv U)

namespace Germ
variable (x : U.val) (w : LocalClass.Germ p f k x.val)
def Correct (v : LocalClass.Germ p f k x.val) :=
  ∀(T : LocalClass.Site p f) (h : x.val∈T.openSet) (i : T.openSet≤U.val) (a:T.Classes k),
    T.atPoint x.val h a = w → T.atPoint x.val h (Site.deriv i d a) = v

theorem exists_unique : ∃!v,Correct d x w v := by
  obtain ⟨T,h,i,a,_,ha,_⟩ := LocalClass.Germ.two U.val x.prop w w
  exact ⟨T.atPoint _ h (Site.deriv i d a),fun L e j b hb =>
    Site.coherent j d i e h b a (hb.trans ha.symm),fun _ hh => (hh T h i a ha).symm⟩

def derivative : LocalClass.Germ p f k x.val := (exists_unique d x w).choose
theorem correct : Correct d x w (derivative d x w) := (exists_unique d x w).choose_spec.1
variable (T : LocalClass.Site p f) (h : x.val∈T.openSet) (i : T.openSet≤U.val) (a:T.Classes k)

theorem formula :
    derivative d x (T.atPoint x.val h a) = T.atPoint x.val h (Site.deriv i d a) :=
  (correct d x _ T h i a rfl).symm

theorem zero : derivative d x (0 : LocalClass.Germ p f k x.val)=0 := by
  obtain ⟨B,hB,j⟩ := LocalClass.Site.below (p:=p) (f:=f) x.val U.val x.prop
  rw [LocalClass.Germ.zero_at B hB,formula d x B hB j,map_zero]
theorem add (v : LocalClass.Germ p f k x.val) :
    derivative d x (w+v)=derivative d x w + derivative d x v := by
  obtain ⟨B,hB,j,a,b,rfl,rfl⟩ := LocalClass.Germ.two U.val x.prop w v
  simp only [LocalClass.Germ.add_at,formula d x B hB j,map_add]

theorem enlarge (u : U≤V) (e : Site.Derv V) (he : Related (Op.res V U u) e d) :
    derivative e (⟨x.val,u x.prop⟩ : V.val) w = derivative d x w := by
  obtain ⟨B,hB,j,a,_,ha,_⟩ := LocalClass.Germ.two U.val x.prop w w
  let y : V.val := ⟨x.val,u x.prop⟩
  rw [←ha,formula e y B hB (j.trans u),formula d x B hB j]
  unfold Site.deriv
  rw [Site.extend j u he]
end Germ
end SharpPeriods.AlgebraicBundleSheaf


end

/-! ## Flatness and the Leibniz rule in every germ -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheaf
open CategoryTheory AlgebraicGeometry LocalPeriods LocalPeriods.LocalClass AlgebraicBundle
open scoped Topology Schemes AlgebraicGeometry
open AlgebraicBundleAction (Vec)
open FormalConnection (Related)
variable {S X Y : Schemes.Space} {p : X ⟶ S} {f : Y ⟶ X}
open LocalClass.Site (res)
variable [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] {k : ℕ}
attribute [local irreducible] Schemes.Regions.covering Embeddings.generators FormalConnection.scheme
  LocalClass.Site.res LocalClass.Site.atPoint
variable [LocallyOfFiniteType S.hom] [QuasiCompact p.left]
  {U V : Op S} (d : Site.Derv U)

namespace Germ
variable (x : U.val) (w : LocalClass.Germ p f k x.val) (e b : Site.Derv U) (r : Γ(S.left,U.val))
theorem sum : derivative (d+e) x w = derivative d x w + derivative e x w := by
  obtain ⟨T,h,i,a,_,rfl,_⟩ := LocalClass.Germ.two U.val x.prop w w
  rw [formula _ x T h i,formula _ x T h i,formula _ x T h i,LocalClass.Germ.add_at]
  unfold Site.deriv
  rw [Site.add,map_add,AddMonoidHom.add_apply]
theorem scale : derivative (r • d) x w = r • derivative d x w := by
  obtain ⟨T,h,i,a,_,rfl,_⟩ := LocalClass.Germ.two U.val x.prop w w
  rw [formula _ x T h i,formula _ x T h i,LocalClass.Germ.smul_at x T h i]
  unfold Site.deriv
  rw [Site.smul,map_smul,AddMonoidHom.smul_apply]
  rfl
theorem leibniz : derivative d x (r • w)=d r • w + r • derivative d x w := by
  obtain ⟨T,h,i,a,_,rfl,_⟩ := LocalClass.Germ.two U.val x.prop w w
  rw [LocalClass.Germ.smul_at x T h i,formula _ x T h i,formula _ x T h i,
    LocalClass.Germ.smul_at x T h i,LocalClass.Germ.smul_at x T h i,LocalClass.Germ.add_at]
  change T.atPoint _ _ ((Site.gauss T.atlas k).apply (Site.slope i d) (Site.algebra i r • a)) = _
  rw [FormalConnection.Flat.leibniz,Site.relation i d]
  rfl
theorem bracket (h : ∀ t,b t=d (e t)-e (d t)) :
    derivative b x w = derivative d x (derivative e x w) - derivative e x (derivative d x w) := by
  obtain ⟨T,hT,i,a,_,rfl,_⟩ := LocalClass.Germ.two U.val x.prop w w
  simp only [formula _ x T hT i,sub_eq_add_neg,LocalClass.Germ.neg_at,LocalClass.Germ.add_at]
  unfold Site.deriv
  rw [(Site.gauss T.atlas k).bracket _ _ _ (Site.bracket i d e b h),sub_eq_add_neg]
end Germ
end SharpPeriods.AlgebraicBundleSheaf


end

/-! ## A differential operator on the algebraic module sheaf of completed classes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheaf
open CategoryTheory AlgebraicGeometry LocalPeriods LocalPeriods.LocalClass AlgebraicBundle
open scoped Topology Schemes AlgebraicGeometry
open AlgebraicBundleAction (Vec)
open FormalConnection (Related)
variable {S X Y : Schemes.Space} {p : X ⟶ S} {f : Y ⟶ X}
open LocalClass.Site (res)
variable [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] {k : ℕ}
attribute [local irreducible] Schemes.Regions.covering Embeddings.generators FormalConnection.scheme
  LocalClass.Site.res LocalClass.Site.atPoint
variable [LocallyOfFiniteType S.hom] [QuasiCompact p.left]
  {U V : Op S} (d : Site.Derv U)

open TopologicalSpace
abbrev Local (p : X ⟶ S) (f : Y ⟶ X) [LocallyOfFiniteType p.left] [IsSeparated p.left]
  [IsClosedImmersion f.left] (k : ℕ) (U : Op S) := Section p f k U.val
variable (z : Local p f k U)
def act : Local p f k U := by
  refine ⟨fun x => Germ.derivative d x (z.val x),fun x => ?_⟩
  obtain ⟨T,h,w,_,⟨i,hw⟩,_⟩ := LocalClass.nearby z z x
  refine ⟨T.openSet,h,homOfLE i,T.rep (Site.deriv i d w),fun y => ⟨y.2,?_⟩⟩
  let t : U.val := ⟨y.val,i y.2⟩
  have hy : z.val t = T.atPoint y.val y.prop w := by unfold LocalClass.Site.atPoint; exact hw _ y.prop
  have he := (congrArg (Germ.derivative d t) hy).trans (Germ.formula d t T y.prop i w)
  unfold LocalClass.Site.atPoint at he
  exact he

theorem represents {T : LocalClass.Site p f} (w : T.Classes k) (i : T.openSet≤U.val) (h : Presents z (T.rep w)) :
    Presents (act d z) (T.rep (Site.deriv i d w)) := by
  refine ⟨i,fun x hx => ?_⟩
  let y : U.val := ⟨x,i hx⟩
  have ht := Germ.formula d y T hx i w
  unfold LocalClass.Site.atPoint at ht
  exact (congrArg (Germ.derivative d y) (h.choose_spec x hx)).trans ht

variable (p f k)
def apply : Local p f k U →+ Local p f k U where
  toFun := act d
  map_zero' := Subtype.ext (funext fun x => Germ.zero d x)
  map_add' z w := Subtype.ext (funext fun x => Germ.add d x (z.val x) (w.val x))
variable {p f k}
theorem sum (e : Site.Derv U) : act (d+e) z=act d z+act e z :=
  Subtype.ext (funext fun x => Germ.sum d x (z.val x) e)
theorem scale (r : Op.ring U) : act (r • d) z=r • act d z :=
  Subtype.ext (funext fun x => Germ.scale d x (z.val x) r)
theorem leibniz (r : Op.ring U) : act d (r • z)=d r • z + r • act d z :=
  Subtype.ext (funext fun x => Germ.leibniz d x (z.val x) r)
theorem bracket (e b : Site.Derv U) (h : ∀t,b t=d (e t)-e (d t)) :
    act b z = act d (act e z) - act e (act d z) :=
  Subtype.ext (funext fun x => Germ.bracket d x (z.val x) e b h)
theorem restricts (i : V ≤ U) (e : Site.Derv V) (h : Related (Op.res U V i) d e) :
    restrict (act d z) i = act e (restrict z i) :=
  Subtype.ext (funext fun y => Germ.enlarge e y (z.val ⟨y.val,i y.prop⟩) i d h)

end SharpPeriods.AlgebraicBundleSheaf


end

/-! ## The canonical global algebraic connection and differential action -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheaf
open CategoryTheory AlgebraicGeometry LocalPeriods LocalPeriods.LocalClass AlgebraicBundle
open scoped Topology Schemes AlgebraicGeometry
open AlgebraicBundleAction (Vec)
open FormalConnection (Related)
variable {S X Y : Schemes.Space} {p : X ⟶ S} {f : Y ⟶ X}
open LocalClass.Site (res)
variable [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] {k : ℕ}
attribute [local irreducible] Schemes.Regions.covering Embeddings.generators FormalConnection.scheme
  LocalClass.Site.res LocalClass.Site.atPoint
variable [LocallyOfFiniteType S.hom] [QuasiCompact p.left]
  {U V : Op S} (d : Site.Derv U)

variable (p f k)
abbrev sections (U : Op S) := Op.sections U (source p f k)
def delta (d : Site.Derv U) : sections p f k U →+ sections p f k U :=
  (read p f k U.val).symm.toAddEquiv.toAddMonoidHom.comp
    ((apply p f k d).comp (read p f k U.val).toAddEquiv.toAddMonoidHom)
theorem evaluates (d : Site.Derv U) (w) :
    read p f k U.val (delta p f k d w) = act d (read p f k U.val w) :=
  (read p f k U.val).apply_symm_apply _

def direction (U : Op S) : Site.Derv U →ₗ[Op.ring U] (sections p f k U →+ sections p f k U) where
  toFun := delta p f k
  map_add' a b := by
    refine AddMonoidHom.ext fun x => (read p f k U.val).injective ?_
    rw [AddMonoidHom.add_apply,map_add,evaluates,evaluates,evaluates,sum]
  map_smul' c a := by
    refine AddMonoidHom.ext fun x => (read p f k U.val).injective ?_
    rw [RingHom.id_apply,AddMonoidHom.smul_apply,map_smul,evaluates,evaluates,scale]

def flat (U : Op S) : FormalConnection.Flat (Op.ring U) (sections p f k U) where
  apply := direction p f k U
  leibniz d c v := by
    change delta p f k d (c • v) = d c • v + c • delta p f k d v
    apply (read p f k U.val).injective
    simp only [map_add (read p f k U.val),map_smul (read p f k U.val),evaluates,leibniz]
  bracket a b c h v := by
    change delta p f k c v = delta p f k a (delta p f k b v) - delta p f k b (delta p f k a v)
    apply (read p f k U.val).injective
    simp only [map_sub,evaluates,bracket a _ b c h]

def connection : AlgebraicBundle.Connection (source p f k) where
  affine := flat p f k
  res {U V} i {d e} h w := by
    let m := Stalk.cut (source p f k) (show V.val≤U.val from i)
    change m (delta p f k d w) = delta p f k e (m w)
    apply (read p f k V.val).injective
    unfold m
    rw [cut,evaluates,evaluates,cut,restricts d _ i e h]

end SharpPeriods.AlgebraicBundleSheaf
