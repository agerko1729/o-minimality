module

public import PeriodPureMoving
public import PeriodPureLink
public import PeriodCompactMotion

@[expose] public section

/-! # Transport along a path corrected on the ambient curve -/

noncomputable section
open Set Function Filter CategoryTheory unitInterval
open scoped Classical Topology
namespace SharpPeriods.PureTravel
open PureMoving PureLink PureGerms PureCup
open Cycles.Chains Cycles.Transport
open RelativeBetti (Family pull)
open DeligneExcision (move)
variable {X:TopCat.{0}} {S:Type} [TopologicalSpace S]{D:S→Set X}{x y:S}{γ:Path x y}

variable (R:Motion D γ)
def finalMap:C(X,X):=⟨fun w=>R.f (1,w),R.f.continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem final_marks (w:X):finalMap R w∈D x ↔ w∈D y:=by
  change R.f (1,w)∈D x ↔ w∈D y
  simpa only [γ.target] using R.marks 1 w

def compact:pair (D y) ⟶ pair (D x) := DeligneExcision.move (finalMap R) (fun w h=>(final_marks R w).mpr h)
def opened:C(Part (D y)ᶜ,Part (D x)ᶜ):=
  ⟨fun z=>⟨finalMap R z.val,fun k=>z.2 ((final_marks R _).mp k)⟩,
    ((finalMap R).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem square:Square (compact R) (opened R):=rfl

theorem acts (v:V X 2):map (compactMap (compact R)) 2 v=v:=by
  let g:=PureGerms.hom (finalMap R)
  let q:TopPair.Homotopy (𝟙 (P X)) g :={
    fst:=⟨R.f,R.fixed,fun _=>rfl⟩
    snd:={ toFun:=fun u=>u.2
           continuous_toFun:=continuous_snd
           map_zero_left:=fun _=>rfl
           map_one_left:=fun z=>False.elim z.2 }
    w:=by ext z;exact False.elim z.1.2 }
  change pull 2 g v=v
  unfold pull
  rw [←Cycles.Transport.homotopy 2 q,CategoryTheory.Functor.map_id]
  rfl

theorem short (C:∀s,Pairing (D s))(u:Rel (D x))(v:Open (D x)):
    (C y).cup (pull 1 (compact R) u) (map (opened R) 1 v)=(C x).cup u v:=by
  rw [natural (compact R) (opened R) _ _ (square R),acts]

end SharpPeriods.PureTravel
end

noncomputable section
open Set Function Filter CategoryTheory unitInterval
open scoped Classical Topology
namespace SharpPeriods.PureTravel
open PureMoving PureLink PureGerms PureCup
open Cycles.Chains Cycles.Transport
open RelativeBetti (Family pull)
open DeligneExcision (move)
variable {X:TopCat.{0}} {S:Type} [TopologicalSpace S]{D:S→Set X}{x y:S}{γ:Path x y}

variable {A B:Type} [TopologicalSpace A][TopologicalSpace B]{G:Family S A}{F:Family S B}
open RelativeBetti.Monodromy (entry pathwise)
open CompactMotion.Marking (space markedPath clock)
open RationalHodge (along)
open RelativeBetti.Local (Stable)

structure Marked (G:Family S A)(D:S→Set X) where
  coord:C(A,X)
  boundary:∀s z,z∈G.bundle.locus s →z∈G.bundle.boundary s →coord z∈D s

structure Removed (F:Family S B)(D:S→Set X) where
  coord:C(B,X)
  avoids:∀s z,z∈F.bundle.locus s →coord z∉D s
  empty:∀s z,z∈F.bundle.locus s →z∉F.bundle.boundary s

def corrected (R:Motion D γ)(G:Family S A)(f:C(A,X)):C(space (G:=G) γ,X):=
  ⟨fun t=>R.f (t.val.1,f t.val.2),R.f.continuous.comp
    ((clock γ).continuous.prodMk (f.continuous.comp (continuous_snd.comp continuous_subtype_val)))⟩

namespace Marked
variable (L:Marked G D)(R:Motion D γ)

def arrow (s:S):G.pair s⟶pair (D s):=(G.iso s).hom ≫
  move ⟨fun w=>L.coord w.val,L.coord.continuous.comp continuous_subtype_val⟩
    (fun w h=>L.boundary _ _ w.prop h)

def cylinder:G.bundle.pull γ ⟶pair (D x):=move (corrected R G L.coord)
  (fun w h=>(R.marks _ _).mpr (L.boundary _ _ w.prop h))

theorem start:entry G γ 0 γ.source ≫L.cylinder R=L.arrow x:=by
  apply pair_ext
  ext w
  exact R.fixed _

theorem finish:entry G γ 1 γ.target ≫L.cylinder R=L.arrow y ≫ compact R:=by
  apply pair_ext
  ext w
  rfl

theorem lower (k:Stable G)(u:Rel (D x)):along G 1 k γ 1 γ.target (pull 1 (L.arrow x) u)=
    pull 1 (L.arrow y) (pull 1 (compact R) u):=by
  rw [←BettiModel.compound,←L.finish R,←L.start R,BettiModel.compound,BettiModel.compound]
  exact pathwise G 1 k γ 1 γ.target _
end Marked

namespace Removed
variable (L:Removed F D)(R:Motion D γ)

def onFiber (s:S):C((F.bundle.fiber s).right,Part (D s)ᶜ):=
  ⟨fun z=>⟨L.coord z.val,L.avoids s _ z.prop⟩,(L.coord.continuous.comp continuous_subtype_val).subtype_mk _⟩

def arrow (s:S):F.pair s ⟶ P (Part (D s)ᶜ):=(F.iso s).hom ≫
  move (L.onFiber s) (fun z h=>(L.empty s _ z.prop h).elim)

def onPath:C(space (G:=F) γ,Part (D x)ᶜ):=
  ⟨fun z=>⟨corrected R F L.coord z,fun k=>L.avoids _ _ z.prop ((R.marks _ _).mp k)⟩,
    (corrected R F L.coord).continuous.subtype_mk _⟩

def cylinder:F.bundle.pull γ ⟶ P (Part (D x)ᶜ):=move (L.onPath R) (fun z h=>(L.empty _ _ z.prop h).elim)

theorem start:entry F γ 0 γ.source ≫ L.cylinder R=L.arrow x:=by
  apply pair_ext
  ext z
  exact Subtype.ext (R.fixed _)

theorem finish:entry F γ 1 γ.target ≫ L.cylinder R=L.arrow y ≫ hom (opened R):=by
  apply pair_ext
  ext z
  rfl

theorem upper (k:Stable F)(u:Open (D x)):along F 1 k γ 1 γ.target (pull 1 (L.arrow x) u)=
    pull 1 (L.arrow y) (map (opened R) 1 u):=by
  unfold PureGerms.map
  rw [←BettiModel.compound,←L.finish R,←L.start R,BettiModel.compound,BettiModel.compound]
  exact pathwise F 1 k γ 1 γ.target _
end Removed
end SharpPeriods.PureTravel
