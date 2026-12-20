module

public import PeriodMixedStalks.Inverse

@[expose] public section

/-!
# A sectionwise partial inverse on algebraic charts near any point
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeBundles HodgeComparison AlgebraicBundleFree.Stalks
variable {S : Schemes.Space} {M N : S.left.Modules} {U V : S.left.Opens}

variable (f : M ⟶ N) [Smooth S.hom]
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]

open MixedComparison (spread spread_stalk spread_cut)
open AlgebraicBundleFree.Presented (vanish)
variable {F : Connection M} {G : Connection N}

theorem choose_near (hf : RationalMorphism.Flat G F f) (z : S.left) (hz : z ∈ U) :
    ∃ (C : Chart N) (_ : C.U.val ≤ U), z ∈ C.U.val ∧ Nonempty (Frame.Basis M C.U.val) ∧
      ∃ t : C.sections →ₗ[C.ring] Op.sections C.U M,
        ∀ v, Map.app f C.U.val (t (Map.app f C.U.val v)) = Map.app f C.U.val v := by
  obtain ⟨p,hx,hz'⟩ := specializes z hz
  let x := Schemes.origin p
  obtain ⟨Y,hy,⟨B⟩⟩ := Frame.local_basis N x
  obtain ⟨Z,hZ,⟨D⟩⟩ := Frame.local_basis M x
  obtain ⟨r,hr⟩ := inverse_stalk hf p
  obtain ⟨V,k,hv,s,hs⟩ := representatives M x (show x ∈ U ⊓ Y ⊓ Z from ⟨⟨hx,hy⟩,hZ⟩)
    (fun i => r (Stalk.gen B x hy i))
  have ku : V ≤ U := (k.trans inf_le_left).trans inf_le_left
  have ky : V ≤ Y := (k.trans inf_le_left).trans inf_le_right
  have kz : V ≤ Z := k.trans inf_le_right
  let A := B.restrict ky
  have hs' (i : Fin A.r) : Stalk.germ M x hv (s i) = r (Stalk.gen A x hv i) :=
    (hs i).trans (congrArg r (Stalk.cut_gen B x hy ky hv i).symm)
  let err := fun i => Map.app f V (spread A s le_rfl (Map.app f V (D.frame kz i))) - Map.app f V (D.frame kz i)
  have he (i) : Stalk.germ N x hv (err i) = 0 := by
    dsimp only [err]
    rw [map_sub,← Map.germ,spread_stalk A s le_rfl hv r hs',← Map.germ]
    exact sub_eq_zero.mpr (hr _)
  obtain ⟨W,j,hw,_,e⟩ := vanish N x hv (fun _ : Empty => 0) err (fun i => i.elim) he
  obtain ⟨C,hc,l⟩ := shrink N W x hw
  let m := l.trans j
  let t := spread A s m
  let u := Map.app f C.U.val
  have ht : (u.comp t).comp u = u := by
    refine (D.frame (m.trans kz)).ext fun i => ?_
    have mg : Stalk.cut M m (D.frame kz i) = D.frame (m.trans kz) i := D.res kz m i
    have hm : Stalk.cut N m (err i) = 0 := by rw [← cut_cut _ j l,e,map_zero]
    dsimp only [err] at hm
    rw [map_sub,Map.cut,← spread_cut A s le_rfl m,Map.cut,mg] at hm
    exact sub_eq_zero.mp hm
  exact ⟨C,m.trans ku,hz'.mem_open C.U.val.isOpen hc,⟨D.restrict (m.trans kz)⟩,
    t,fun v => LinearMap.congr_fun ht v⟩

end SharpPeriods.MixedStalks
