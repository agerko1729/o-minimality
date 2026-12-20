module

public import PeriodAlgebraicBundleRestriction.Sections

@[expose] public section

/-! # Comparing scalar germs under a scheme morphism -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRestriction

open AlgebraicBundle CategoryTheory AlgebraicGeometry ArithmeticPullback
open scoped AlgebraicGeometry Schemes
variable {X Y : Schemes.Space} {M : X.left.Modules} {N : Y.left.Modules} {F : Connection M} {G : Connection N}
    (f : X ⟶ Y) (e : Identifies F G id (Schemes.along f)) {V : Y.left.Opens}

theorem scalar (x : Schemes.Point X) (hx : Schemes.origin x∈f.left ⁻¹ᵁ V) (c : Γ(Y.left,V)) :
    Stalk.char x (Stalk.scalar _ hx (f.left.app V c)) =
    Stalk.char (Schemes.along f x) (Stalk.scalar (Schemes.origin (Schemes.along f x)) hx c) := by
  let a := Y.left.presheaf.germ V (f.left (Schemes.origin x)) hx c
  have he := ConcreteCategory.congr_hom (Scheme.stalkClosedPointTo_comp x.left f.left) a
  have h := f.left.germ_stalkMap_apply V (Schemes.origin x) hx c
  exact (congrArg (Stalk.char x) h.symm).trans he.symm

namespace Represents
variable {f e} {U : X.left.Opens} {v v' : Γ(N,V)} {w w' : Γ(M,U)}
theorem restrict {V' : Y.left.Opens} {U' : X.left.Opens} (i : V'≤V) (j : U'≤U) (g : U'≤f.left ⁻¹ᵁ V')
    (h : Represents f e v w) : Represents f e (Stalk.cut N i v) (Stalk.cut M j w) := by
  intro x hx a
  exact (a.restrict j hx w).trans ((h x (j hx) a).trans ((e.equiv x a).restrict i (g hx) v).symm)
theorem add (g : U≤f.left ⁻¹ᵁ V) (h : Represents f e v w) (h' : Represents f e v' w') :
    Represents f e (v+v') (w+w') := by
  intro x hx a
  have hy : Schemes.origin (Schemes.along f x) ∈ V := g hx
  have hr := congrArg₂ (·+·) (h x hx a) (h' x hx a)
  simp only [Dual.eq_germ _ _ hx,Dual.eq_germ _ _ hy,map_add] at hr ⊢
  exact hr
theorem smul {t : Γ(M,f.left ⁻¹ᵁ V)} (h : Represents f e v t) (c : Γ(Y.left,V)) :
    Represents f e (c • v) (f.left.app V c • t) := by
  intro x hx a
  have hy : Schemes.origin (Schemes.along f x) ∈ V := hx
  have hr := h x hx a
  simp only [Dual.eq_germ _ _ hx,Dual.eq_germ _ _ hy,Stalk.germ_smul,map_smulₛₗ] at hr ⊢
  exact congrArg₂ (· • ·) (scalar f x hx c) hr
end Represents

end SharpPeriods.AlgebraicBundleRestriction


end

/-! ## The morphism adjoint to pullback of matching regular sections -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRestriction

open AlgebraicBundle CategoryTheory AlgebraicGeometry ArithmeticPullback
open scoped AlgebraicGeometry Schemes
variable {X Y : Schemes.Space} {M : X.left.Modules} {N : Y.left.Modules} {F : Connection M} {G : Connection N}
    (f : X ⟶ Y) (e : Identifies F G id (Schemes.along f)) {V : Y.left.Opens}

def assemble {L : Y.left.Modules}
    (p : ∀V : Y.left.Opens,Γ(N,V) →ₗ[Γ(Y.left,V)] Γ(L,V))
    (h : ∀ {U V : Y.left.Opens} (i : U≤V) s,p U (Stalk.cut N i s) = Stalk.cut L i (p V s)) : N ⟶ L := ⟨{
  app U := ModuleCat.ofHom (p U.unop)
  naturality {U V} g := by ext v;exact h (leOfHom g.unop) v }⟩

abbrev forward := (Scheme.Modules.pushforward f.left).obj M
def Realizes (p : N ⟶ forward (M := M) f) :=
  ∀ (W : Y.left.Opens) (s : Γ(N,W)),Represents f e s (show Γ(M,f.left ⁻¹ᵁ W) from p.app W s)
def All := ∀ (W : Y.left.Opens) (s : Γ(N,W)),∃ t : Γ(M,f.left ⁻¹ᵁ W),Represents f e s t
variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
theorem determines {p q : N ⟶ forward (M := M) f} (hp : Realizes f e p) (hq : Realizes f e q) : p=q := by
  refine Scheme.Modules.hom_ext p q fun V => ?_
  ext v
  exact unique f e (hp V v) (hq V v)
namespace All
variable {f e} (h : All f e)
def pull (V : Y.left.Opens) : Γ(N,V) →ₗ[Γ(Y.left,V)] Γ(forward (M := M) f,V) where
  toFun s := (h V s).choose
  map_add' v w := unique f e (h V _).choose_spec ((h V v).choose_spec.add le_rfl (h V w).choose_spec)
  map_smul' c v := unique f e (h V _).choose_spec ((h V v).choose_spec.smul c)
theorem natural {U : Y.left.Opens} (i : U ≤ V) (v : Γ(N,V)) :
    h.pull U (Stalk.cut N i v) = Stalk.cut (forward (M := M) f) i (h.pull V v) :=
  unique f e (h _ _).choose_spec ((h V v).choose_spec.restrict i (show f.left ⁻¹ᵁ U≤f.left ⁻¹ᵁ V from fun _ hx => i hx) le_rfl)
def morphism : N ⟶ forward (M := M) f := assemble h.pull (fun i v => h.natural i v)
theorem realizes : Realizes f e h.morphism := fun V s => (h V s).choose_spec
end All
variable [Smooth Y.hom] [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
theorem all (hF : Rational F) (hG : RegularSingular G) : All f e :=
  fun _ s => (restriction f e hF hG le_rfl s).exists
theorem morphism (hF : Rational F) (hG : RegularSingular G) : ∃! p,Realizes f e p :=
  let h := all f e hF hG
  ⟨h.morphism,h.realizes,fun _ h' => determines _ _ h' h.realizes⟩

end SharpPeriods.AlgebraicBundleRestriction
