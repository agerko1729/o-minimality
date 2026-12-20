module

public import PeriodFreeConnection.Model

@[expose] public section

/-!
# Extending maps out of a framed free sheaf
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct

namespace SharpPeriods.TensorConnection

open CategoryTheory AlgebraicGeometry AlgebraicBundle FreeConnection
open scoped AlgebraicGeometry Schemes

variable {A : Type} [CommRing A] [Algebra ℂ A] {r : ℕ}

variable {X : Scheme.{0}} {N M : X.Modules} {U V W : X.Opens}

theorem twice_cut (h : V ≤ U) (l : W ≤ V) (x : Γ(M,U)) :
    Stalk.cut M l (Stalk.cut M h x) = Stalk.cut M (l.trans h) x := by
  exact ConcreteCategory.congr_hom
    (M.presheaf.map_comp (homOfLE h).op (homOfLE l).op).symm x

theorem cut_same (x : Γ(M,U)) : Stalk.cut M le_rfl x = x :=
  ConcreteCategory.congr_hom (M.presheaf.map_id (.op U)) x

abbrev action (f : M ⟶ N) (U : X.Opens) : Γ(M,U) →ₗ[Γ(X,U)] Γ(N,U) :=
  (f.val.app (.op U)).hom

theorem action_cut (f : M ⟶ N) (h : V ≤ U) (x : Γ(M,U)) :
    action f V (Stalk.cut M h x) = Stalk.cut N h (action f U x) :=
  ConcreteCategory.congr_hom (f.val.naturality (homOfLE h).op) x

variable (e : Frame.Basis M ⊤) (g : Fin e.r → Γ(N,⊤))

def extend (U : X.Opens) : Γ(M,U) →ₗ[Γ(X,U)] Γ(N,U) :=
  (e.frame le_top).constr Γ(X,U) fun i => Stalk.cut N le_top (g i)

theorem at_basis (U : X.Opens) (i : Fin e.r) :
    extend e g U (e.frame le_top i) = Stalk.cut N le_top (g i) :=
  Module.Basis.constr_basis _ _ _ _

theorem extend_res (h : V ≤ U) (w : Γ(M,U)) :
    extend e g V (Stalk.cut M h w) = Stalk.cut N h (extend e g U w) := by
  have a (L : X.Modules) (x : Γ(X,U)) (t : Γ(L,U)) :
      Stalk.cut L h (x • t) = Stalk.cutRing h x • Stalk.cut L h t :=
    PresheafOfModules.map_smul L.val (homOfLE h).op x t
  have b (i : Fin e.r) : Stalk.cut M h (e.frame le_top i) = e.frame le_top i := e.res _ _ _
  rw [← (e.frame (show U ≤ ⊤ from le_top)).sum_repr w]
  simp only [map_sum,map_smul,a,b,at_basis,twice_cut]

def morphism : M ⟶ N where
  val := {
    app U := ModuleCat.ofHom (extend e g U.unop)
    naturality {U V} h := by
      apply ConcreteCategory.hom_ext
      intro w
      exact extend_res e g (leOfHom h.unop) w }

theorem determined {f g : M ⟶ N} (he : ∀ i, action f ⊤ (e.frame le_rfl i) =
    action g ⊤ (e.frame le_rfl i)) : f = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨U⟩
  apply ModuleCat.hom_ext
  apply (e.frame le_top).ext
  intro i
  change action f U (e.frame le_top i) = action g U (e.frame le_top i)
  have h : Stalk.cut M (show U ≤ ⊤ from le_top) (e.frame le_rfl i) = e.frame le_top i :=
    e.res _ _ _
  rw [← h,action_cut,action_cut,he]

end SharpPeriods.TensorConnection
