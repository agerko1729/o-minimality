module

public import PeriodTransverseBetti.Open

@[expose] public section

/-!
# Trivialization of a sheaf on a convex window
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Local systems on the sheaf of germs
-/

section n0frame

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Mod Psh)
open scoped Classical

open DerivedImage
attribute [local instance] HasDerivedCategory.standard
variable {X Y : TopCat.{0}}
open scoped Topology
open RelativeBetti
structure Window (U : Opens X) (A : Sh X) where
  rank : ℕ
  sections : V rank ⟶ (global U).obj A
  germs : ∀x : U, Bijective (fun v => A.presheaf.germ U x.val x.2 (sections v))

def Frames (A : Sh X) (x : X) := ∃U : Opens X,x∈U ∧ Nonempty (Window U A)

namespace Window
variable {U : Opens X} {A : Sh X} (a : Window U A)
def inside {W : Opens X} (h : W ≤ U) : Window W A where
  rank := a.rank
  sections := a.sections ≫ Image.cut A.presheaf h
  germs x := by
    have e (v) : A.presheaf.germ W x.val x.2 ((a.sections ≫ Image.cut A.presheaf h) v) =
        A.presheaf.germ U x.val (h x.2) (a.sections v) :=
      A.presheaf.germ_res_apply (homOfLE h) x.val x.2 _
    refine (funext e).symm ▸ ?_
    exact a.germs ⟨x.val,h x.2⟩

def pull (f : Y ⟶ X) : Window ((Opens.map f).obj U) (moved f A) where
  rank := a.rank
  sections := a.sections ≫ (send f A).hom.app (op U)
  germs y := by
    let x : U := ⟨f y.val,y.prop⟩
    have e (v) : (moved f A).presheaf.germ ((Opens.map f).obj U) y.val y.prop
        ((a.sections ≫ (send f A).hom.app (op U)) v) =
          (transfer f A y.val).hom (A.presheaf.germ U x.val x.2 (a.sections v)) := (sent _ _ _ _ _ _).symm
    refine (funext e).symm ▸ ?_
    exact ((ConcreteCategory.isIso_iff_bijective _).mp (transfer f A y.val).isIso_hom).comp (a.germs x)

def read (x : U) := Equiv.ofBijective _ (a.germs x)
def coord (t : (global U).obj A) (x : U) := (a.read x).symm (A.presheaf.germ U x.val x.2 t)

theorem constant (t : (global U).obj A) : IsLocallyConstant (a.coord t) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  have hx : A.presheaf.germ U x.val x.2 (a.sections (a.coord t x)) = A.presheaf.germ U x.val x.2 t :=
    (a.read x).apply_symm_apply _
  obtain ⟨W,hx,i,j,e⟩ := A.presheaf.germ_eq x.val x.2 x.2 _ _ hx
  filter_upwards [continuous_subtype_val.continuousAt (W.2.mem_nhds hx)] with y hy
  refine (a.read y).symm_apply_eq.mpr ?_
  exact (A.presheaf.germ_res_apply j _ hy t).symm.trans
    ((congrArg (A.presheaf.germ W _ hy) e.symm).trans (A.presheaf.germ_res_apply i _ hy _))

theorem bijective [ConnectedSpace U] : Bijective a.sections := by
  let x : U := Classical.choice inferInstance
  refine ⟨fun u v e => (a.germs x).1 (congrArg _ e),fun t => ⟨a.coord t x,?_⟩⟩
  refine TopCat.Presheaf.section_ext A _ _ _ fun y hy => ?_
  rw [(a.constant t).apply_eq_of_preconnectedSpace x ⟨y,hy⟩]
  exact (a.read ⟨y,hy⟩).apply_symm_apply _

end Window

end n0frame

/-!
## Trivialization of a sheaf on a convex window
-/

section n0comparison

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Mod Psh)
open scoped Classical

open DerivedImage
attribute [local instance] HasDerivedCategory.standard
variable {X Y : TopCat.{0}}
open scoped Topology
open RelativeBetti

theorem connected {Z : Set X} (x : Z) (c : Contraction x.val Z) : IsConnected Z := by
  let h : (ContinuousMap.const Z x).Homotopy (ContinuousMap.id Z) :=
    { toFun y := ⟨c.path y,c.within _ _⟩
      continuous_toFun := c.path.continuous.subtype_mk _
      map_zero_left y := Subtype.ext (c.start y)
      map_one_left y := Subtype.ext (c.finish y) }
  have _ := (contractible_iff_id_nullhomotopic Z).mpr ⟨x,⟨h.symm⟩⟩
  exact isConnected_iff_connectedSpace.mpr inferInstance

namespace Window
variable {U : Opens X} {A : Sh X} (a : Window U A)
theorem bound (T : Opens (block U)) : (incl U).obj T ≤ U := by
  rintro _ ⟨x,_,rfl⟩
  exact x.2
def arrow : (Functor.const (Opens (block U))ᵒᵖ).obj (V a.rank) ⟶ ((trim U).obj A).obj where
  app T := a.sections ≫ Image.cut A.presheaf (bound T.unop)
  naturality T W i := by
    ext v
    exact (Image.cut_cut A.presheaf (leOfHom ((incl U).map i.unop)) (bound T.unop) (a.sections v)).symm

theorem isIso (h : Cell U) : IsIso ((Image.sheafify (block U)).map a.arrow) := by
  apply Image.local_iso
  intro x W hw
  obtain ⟨T,ho,hx,hT,⟨K⟩⟩ := h.basis x W (W.isOpen.mem_nhds hw)
  let V : Opens (block U) := ⟨T,ho⟩
  have ht : IsConnected T := connected (X := block U) ⟨x,hx⟩ K.toContraction
  have _ : ConnectedSpace ((incl U).obj V) :=
    isConnected_iff_connectedSpace.mp (ht.image (sub U) (sub U).hom.continuous.continuousOn)
  exact ⟨V,hx,hT,(ConcreteCategory.isIso_iff_bijective _).mpr (a.inside (bound V)).bijective⟩

def trivialize (h : Cell U) : cst (block U) a.rank ≅ (trim U).obj A :=
  @asIso _ _ _ _ _ (a.isIso h) ≪≫ (asIso (sheafificationAdjunction (Image.J (block U)) Mod).counit).app ((trim U).obj A)

include a in
theorem acyclic (h : Cell U) (K : CochainComplex (Sh X) ℕ) (u : (atNatZero X).obj A ⟶ K)
    (hu : QuasiIso u) (hs : ∀ n,TopCat.Sheaf.IsFlasque (K.X n)) (n : ℕ) (hn : n≠0) :
    IsZero (((evaluated U).obj K).homology n) :=
  (finite_rank (X := block U) h n hn a.rank).of_iso
    (openIso U A K u hu hs n ≪≫ (H (block U) n).mapIso (a.trivialize h).symm)
end Window

end n0comparison

end
end SharpPeriods.TransverseBetti
