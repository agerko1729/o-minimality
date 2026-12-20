module

public import PeriodMixedComparison.Cohomology

@[expose] public section

/-!
# Algebraic retractions of subbundles near an arbitrary scheme point
-/

namespace SharpPeriods.MixedComparison

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods GeometricComparison HodgeBundles HodgeComparison

set_option autoImplicit false

noncomputable section

/-!
## Extending a linear map of stalks to a neighborhood
-/

section cSpread

open scoped Classical Topology AlgebraicGeometry Schemes
variable {S : Schemes.Space} {M N L : S.left.Modules} {U : S.left.Opens}
open AlgebraicBundleFree.Presented
variable {V W : S.left.Opens} {x : S.left}
theorem represent {n : ℕ} (hx : x ∈ U) (v : Fin n → Stalk.space N x) :
    ∃ (V : S.left.Opens) (_ : V ≤ U) (hv : x ∈ V) (s : Fin n → Γ(N,V)),
      ∀ i, Stalk.germ N x hv (s i) = v i := by
  choose W k h a ha using fun i => Stalk.representative N x hx (v i)
  let V := U ⊓ ⨅ i,W i
  have hv : x ∈ V := by
    refine ⟨hx,?_⟩
    change x ∈ (↑(⨅ i,W i) : Set S.left)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact mem_iInter.mpr h
  have e (i) : V ≤ W i := inf_le_right.trans (iInf_le _ i)
  exact ⟨V,inf_le_left,hv,fun i => Stalk.cut N (e i) (a i),fun i => (Stalk.germ_cut N x _ _ _).trans (ha i)⟩

variable (B : Frame.Basis M U) (s : Fin B.r → Γ(N,U)) (k : V ≤ U)

def spread : Γ(M,V) →ₗ[Γ(S.left,V)] Γ(N,V) :=
  (B.frame k).constr Γ(S.left,V) (fun i => Stalk.cut N k (s i))

theorem spread_eq (i) : spread B s k (B.frame k i) = Stalk.cut N k (s i) := Module.Basis.constr_basis ..

theorem spread_cut (j : W ≤ V) (a : Γ(M,V)) :
    spread B s (j.trans k) (Stalk.cut M j a) = Stalk.cut N j (spread B s k a) := by
  have he (i) : Stalk.cut M j (B.frame k i) = B.frame (j.trans k) i := B.res k j i
  rw [← (B.frame k).sum_repr a]
  simp only [map_sum,map_smul,cut_smul,he,spread_eq,cut_cut]

theorem spread_stalk (hx : x ∈ V) (f : Stalk.space M x →ₗ[Stalk.ring x] Stalk.space N x)
    (hs : ∀ i, Stalk.germ N x (k hx) (s i) = f (Stalk.gen B x (k hx) i)) (a : Γ(M,V)) :
    Stalk.germ N x hx (spread B s k a) = f (Stalk.germ M x hx a) := by
  rw [← (B.frame k).sum_repr a]
  simp only [map_sum,map_smul,Stalk.germ_smul,spread_eq,Stalk.germ_cut,hs,Stalk.cut_gen B x (k hx) k hx]

end cSpread

/-!
## Algebraic retractions of subbundles near an arbitrary scheme point
-/

section cRet

open scoped Classical Topology AlgebraicGeometry Schemes
variable {S : Schemes.Space} {M N L : S.left.Modules} {U : S.left.Opens}
open AlgebraicBundleFree.Presented
variable {V W : S.left.Opens} {x : S.left}
variable [Smooth S.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
variable (X : Part M)

theorem local_split (hx : x ∈ U) :
    ∃ (C : Chart M) (_ : C.U.val ≤ U), x ∈ C.U.val ∧ Nonempty (Frame.Basis X.N C.U.val) ∧
      ∃ r : C.sections →ₗ[C.ring] Op.sections C.U X.N, LeftInverse r (Map.app X.i C.U.val) := by
  obtain ⟨Y,hy,⟨B⟩⟩ := Frame.local_basis M x
  obtain ⟨Z,hz,⟨D⟩⟩ := Frame.local_basis X.N x
  obtain ⟨r,hr⟩ := X.split x
  obtain ⟨V,k,hv,s,hs⟩ := represent (show x ∈ U ⊓ Y ⊓ Z from ⟨⟨hx,hy⟩,hz⟩) (fun i => r (Stalk.gen B x hy i))
  have ku : V ≤ U := (k.trans inf_le_left).trans inf_le_left
  have ky : V ≤ Y := (k.trans inf_le_left).trans inf_le_right
  have kz : V ≤ Z := k.trans inf_le_right
  let B' := B.restrict ky
  have hs' (i : Fin B'.r) : Stalk.germ X.N x hv (s i) = r (Stalk.gen B' x hv i) :=
    (hs i).trans (congrArg r (Stalk.cut_gen B x hy ky hv i).symm)
  let err := fun i => spread B' s le_rfl (Map.app X.i V (D.frame kz i)) - D.frame kz i
  have he (i) : Stalk.germ X.N x hv (err i) = 0 := by
    dsimp only [err]
    rw [map_sub,spread_stalk B' s le_rfl hv r hs',← Map.germ]
    exact sub_eq_zero.mpr (hr _)
  obtain ⟨W,j,hw,_,he'⟩ := vanish X.N x hv (fun _ : Empty => 0) err (fun i => i.elim) he
  obtain ⟨C,hc,l⟩ := shrink M W x hw
  have m := l.trans j
  let f := spread B' s m
  have hf : f.comp (Map.app X.i C.U.val) = LinearMap.id := by
    refine (D.frame (m.trans kz)).ext fun i => ?_
    have mg : Stalk.cut X.N m (D.frame kz i) = D.frame (m.trans kz) i := D.res kz m i
    have hm : Stalk.cut X.N m (err i) = 0 := by rw [← cut_cut _ j l,he',map_zero]
    dsimp only [err] at hm
    rw [map_sub,← spread_cut B' s le_rfl m,Map.cut,mg] at hm
    exact sub_eq_zero.mp hm
  exact ⟨C,m.trans ku,hc,⟨D.restrict (m.trans kz)⟩,f,fun a => LinearMap.congr_fun hf a⟩

end cRet

end
end SharpPeriods.MixedComparison
