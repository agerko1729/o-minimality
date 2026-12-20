module

public import PeriodRationalMorphism.Inverse

@[expose] public section

/-!
# The unique morphism of sheaves realizing the local values
-/

namespace SharpPeriods.RationalMorphism

open Set Function Filter AlgebraicBundle RationalEtale RationalTransport

set_option autoImplicit false

noncomputable section

/-!
## Complex point evaluations separate bundle sections
-/

section mSeparate

open CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
variable {U : X.left.Opens}
variable [Smooth X.hom]

theorem frame_separates (C : Chart M) (a b : C.sections)
    (h : ∀ x ∈ Op.locus C.U, ∀ w : Dual M x, w.eval a = w.eval b) : a = b := by
  apply C.frame.repr.injective
  ext i
  apply RationalSections.coordinate_ext C.coordinates
  intro x
  let w := Dual.extend C.U (Op.mem _ x) C.basis (Pi.single i 1)
  have he (v : C.sections) : w.eval v = x (C.frame.repr v i) := by
    rw [Dual.coordinates _ _ (Op.mem _ x) C.basis]
    simp only [w,Dual.vec_extend,value,Pi.single_apply,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact (he a).symm.trans ((h _ (Op.mem _ x) w).trans (he b))

abbrev sheaf (M : X.left.Modules) : TopCat.Sheaf AddCommGrpCat X.left := ⟨M.presheaf,M.isSheaf⟩

omit [Smooth X.hom] in
theorem covers (T : U → X.left.Opens) (h : ∀ x, x.val ∈ T x) : U ≤ iSup T :=
  fun x hx => le_iSup T ⟨x,hx⟩ (h ⟨x,hx⟩)

variable [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem separates (a b : Γ(M,U))
    (h : ∀ x, Schemes.origin x ∈ U → ∀ w : Dual M x, w.eval a = w.eval b) : a = b := by
  choose C hc hu using fun i : U => shrink M U i.val i.prop
  refine (sheaf M).eq_of_locally_eq' (fun i => (C i).U.val) U (fun i => homOfLE (hu i))
    (covers _ hc) a b fun i => ?_
  apply frame_separates (C i)
  intro x hx w
  exact (w.restrict (hu i) hx a).trans ((h x (hu i hx) w).trans (w.restrict (hu i) hx b).symm)

end mSeparate

/-!
## Gluing the local pullbacks of sections
-/

section mGlue

open CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
variable {U : X.left.Opens}
variable (e : Family M N)

def Represents (v : Γ(N,U)) (w : Γ(M,U)) :=
  ∀ x, Schemes.origin x ∈ U → ∀ a : Dual M x, a.eval w = (e x a).eval v

def Lifts (U : X.left.Opens) := ∀ v : Γ(N,U), ∃ w : Γ(M,U), Represents e v w

def Algebraic := ∀ U : X.left.Opens, ∀ x ∈ U, ∃ V : X.left.Opens, x ∈ V ∧ V ≤ U ∧ Lifts e V

variable {e}
theorem Represents.restrict {V : X.left.Opens} (i : V ≤ U)
    {v : Γ(N,U)} {w : Γ(M,U)} (h : Represents e v w) :
    Represents e (Stalk.cut N i v) (Stalk.cut M i w) := by
  intro x hx a
  rw [a.restrict i hx,(e x a).restrict i hx,h x (i hx)]

theorem Represents.add {v v' : Γ(N,U)} {w w' : Γ(M,U)}
    (h : Represents e v w) (h' : Represents e v' w') :
    Represents e (v+v') (w+w') := by
  intro x hx a
  have hr := congrArg₂ (· + ·) (h x hx a) (h' x hx a)
  simp only [Dual.eq_germ _ _ hx,map_add] at hr ⊢
  exact hr

theorem Represents.smul {v : Γ(N,U)} {w : Γ(M,U)} (h : Represents e v w) (c : Γ(X.left,U)) :
    Represents e (c • v) (c • w) := by
  intro x hx a
  have hr := h x hx a
  simp only [Dual.eq_germ _ _ hx,Stalk.germ_smul,map_smulₛₗ] at hr ⊢
  rw [hr]

variable [AlgebraicGeometry.Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem Represents.unique {v : Γ(N,U)} {w w' : Γ(M,U)}
    (h : Represents e v w) (h' : Represents e v w') : w = w' :=
  separates _ _ (fun x hx a => (h x hx a).trans (h' x hx a).symm)

theorem Algebraic.lifts (h : Algebraic e) (U : X.left.Opens) : Lifts e U := by
  intro v
  choose T ht i hi using fun x : U => h U x.val x.prop
  choose w hw using fun x => hi x (Stalk.cut N (i x) v)
  have hc : M.presheaf.IsCompatible T w := by
    intro j k
    change Stalk.cut M (show T j ⊓ T k ≤ T j from inf_le_left) (w j) =
      Stalk.cut M (show T j ⊓ T k ≤ T k from inf_le_right) (w k)
    apply separates
    intro p hp a
    rw [a.restrict _ hp,a.restrict _ hp,hw j p hp.1,hw k p hp.2,
      (e p a).restrict _ hp.1,(e p a).restrict _ hp.2]
  obtain ⟨y,hy,_⟩ := (sheaf M).existsUnique_gluing' T U (fun x => homOfLE (i x)) (covers T ht) w hc
  refine ⟨y,fun p hp a => ?_⟩
  let x : U := ⟨Schemes.origin p,hp⟩
  have he : Stalk.cut M (i x) y = w x := hy x
  rw [← a.restrict (i x) (ht x),he,hw x _ (ht x),(e p a).restrict _ (ht x)]

end mGlue

/-!
## The unique morphism of sheaves realizing the local values
-/

section mHom

open CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
variable {U : X.left.Opens}
variable {e : Family M N}

def Realizes (e : Family M N) (f : N ⟶ M) :=
  ∀ U : X.left.Opens, ∀ v : Γ(N,U), Represents e v (f.app U v)

variable [AlgebraicGeometry.Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
namespace Algebraic
variable (h : Algebraic e)

def pull (U : X.left.Opens) : Γ(N,U) →ₗ[Γ(X.left,U)] Γ(M,U) where
  toFun v := (h.lifts U v).choose
  map_add' v w := (h.lifts U _).choose_spec.unique ((h.lifts U v).choose_spec.add (h.lifts U w).choose_spec)
  map_smul' c v := (h.lifts U _).choose_spec.unique ((h.lifts U v).choose_spec.smul c)

theorem evaluate (v : Γ(N,U)) : Represents e v (h.pull U v) := (h.lifts U v).choose_spec

theorem natural {V : X.left.Opens} (i : V ≤ U) (v : Γ(N,U)) :
    h.pull V (Stalk.cut N i v) = Stalk.cut M i (h.pull U v) :=
  (h.evaluate _).unique ((h.evaluate v).restrict i)

def morphism : N ⟶ M := ⟨{
  app U := ModuleCat.ofHom (h.pull U.unop)
  naturality {U V} f := by
    ext v
    exact h.natural (leOfHom f.unop) v }⟩

theorem realizes : Realizes e h.morphism := fun _ v => h.evaluate v
end Algebraic

theorem Realizes.unique {f g : N ⟶ M} (h : Realizes e f) (h' : Realizes e g) : f = g := by
  refine Scheme.Modules.hom_ext f g fun U => ?_
  ext v
  exact (h U v).unique (h' U v)

theorem realize (h : Algebraic e) : ∃! f, Realizes e f :=
  ⟨h.morphism,h.realizes,fun _ hg => hg.unique h.realizes⟩

end mHom

end
end SharpPeriods.RationalMorphism
