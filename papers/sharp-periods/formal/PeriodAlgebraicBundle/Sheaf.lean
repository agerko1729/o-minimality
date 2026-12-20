module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

@[expose] public section

/-! # Local frames of a sheaf of modules on a scheme -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Frame

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

variable {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)

abbrev Local := SheafOfModules.over M U
abbrev One (U : X.Opens) := SheafOfModules.unit (X.ringCatSheaf.over U)
abbrev Free (U : X.Opens) (I : Type) := SheafOfModules.free (R := X.ringCatSheaf.over U) I
abbrev Triv (I : Type) := Free U I ≅ Local M U

variable {M U} {I : Type} (f : Triv M U I)

def inject (i : I) : One U ⟶ Local M U := SheafOfModules.ιFree i ≫ f.hom

def proj (i : I) : Local M U ⟶ One U :=
  f.inv ≫ Sigma.desc (fun j => if j=i then 𝟙 (One U) else 0)

set_option backward.isDefEq.respectTransparency false in
theorem inj_proj (i j : I) : inject f i ≫ proj f j = if i=j then 𝟙 (One U) else 0 := by
  rw [inject,proj,Category.assoc,f.hom_inv_id_assoc]
  exact Sigma.ι_comp_desc (fun k => if k=j then 𝟙 (One U) else 0) i

theorem inj_ext {Q : SheafOfModules (X.ringCatSheaf.over U)} {a b : Local M U ⟶ Q}
    (h : ∀ i, inject f i ≫ a = inject f i ≫ b) : a = b := by
  apply (cancel_epi f.hom).mp
  apply Sigma.hom_ext
  intro i
  exact (Category.assoc _ _ _).symm.trans ((h i).trans (Category.assoc _ _ _))

theorem total [Fintype I] : ∑ i, proj f i ≫ inject f i = 𝟙 (Local M U) := by
  apply inj_ext f
  intro i
  rw [Preadditive.comp_sum,Finset.sum_eq_single i]
  · simp only [← Category.assoc,inj_proj,↓reduceIte,Category.id_comp,Category.comp_id]
  · intro j _ he
    simp only [← Category.assoc,inj_proj,ite_eq_right he.symm,zero_comp]
  simp

variable {V : X.Opens} (h : V ≤ U)

def gen (i : I) : Γ(X,V) →ₗ[Γ(X,V)] Γ(M,V) :=
  ((inject f i).val.app (.op (Over.mk (homOfLE h)))).hom

def coeff (i : I) : Γ(M,V) →ₗ[Γ(X,V)] Γ(X,V) :=
  ((proj f i).val.app (.op (Over.mk (homOfLE h)))).hom

def vec (i : I) : Γ(M,V) := gen f h i 1

theorem pairing (i j : I) : coeff f h j (vec f h i) = if i=j then 1 else 0 := by
  let ev : (One U ⟶ One U) → Γ(X,V) :=
    fun a => (a.val.app (.op (Over.mk (homOfLE h)))).hom (1 : Γ(X,V))
  change ev (inject f i ≫ proj f j) = _
  rw [inj_proj]
  split <;> rfl

theorem eval_gen (i : I) (a : Γ(X,V)) : gen f h i a = a • vec f h i := by
  rw [vec,← map_smul,smul_eq_mul,mul_one]

theorem expand [Fintype I] (x : Γ(M,V)) : ∑ i, coeff f h i x • vec f h i = x := by
  let ev : (Local M U ⟶ Local M U) →+ Γ(M,V) :=
    { toFun := fun a => (a.val.app (.op (Over.mk (homOfLE h)))).hom x,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  simp only [← eval_gen]
  change ∑ i, ev (proj f i ≫ inject f i) = x
  rw [← map_sum,total]
  rfl

theorem independent [Fintype I] : LinearIndependent Γ(X,V) (vec f h) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  have he := congrArg (coeff f h j) ha
  simpa [map_sum,map_smul,pairing] using he

def basis [Fintype I] : Module.Basis I Γ(X,V) Γ(M,V) :=
  Module.Basis.mk (independent f h) (fun x _ => by
    rw [← expand f h x]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))))

theorem basis_eq [Fintype I] (i : I) : basis f h i = vec f h i := Module.Basis.mk_apply _ _ _

end SharpPeriods.AlgebraicBundle.Frame


end

/-! ## Restriction of frames and epimorphisms -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Frame
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

variable {X : Scheme.{0}} {M : X.Modules} {U V W : X.Opens} {I : Type}

def restrictTriv (f : Triv M U I) (h : V ≤ U) : Triv M V I :=
  let F := SheafOfModules.overMap X.ringCatSheaf (homOfLE h)
  let η := (SheafOfModules.overMapUnitIso (R := X.ringCatSheaf) (homOfLE h)).symm
  SheafOfModules.mapFreeIso F I η ≪≫ F.mapIso f ≪≫
    (SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE h)).app M

theorem restrictEpi (f : Free U I ⟶ Local M U) [Epi f] (h : V ≤ U) :
    ∃ g : Free V I ⟶ Local M V, Epi g := by
  let F := SheafOfModules.overMap X.ringCatSheaf (homOfLE h)
  let η := (SheafOfModules.overMapUnitIso (R := X.ringCatSheaf) (homOfLE h)).symm
  let _ := F.map_epi f
  let α : Free V I ≅ F.obj (Free U I) := SheafOfModules.mapFreeIso F I η
  let β : F.obj (Local M U) ≅ Local M V := (SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE h)).app M
  exact ⟨α.hom ≫ F.map f ≫ β.hom,inferInstance⟩

theorem covered (q : SheafOfModules.LocalGeneratorsData M) (x : X) :
    ∃ i, x ∈ q.X i := by
  obtain ⟨V,g,hg,hx⟩ := q.coversTop ⊤ x (by trivial)
  obtain ⟨i,⟨f⟩⟩ := (Sieve.mem_ofObjects_iff q.X g).mp hg
  exact ⟨i,leOfHom f hx⟩

theorem vec_res (f : Triv M U I) (h : V ≤ U) (g : W ≤ V) (i : I) :
    M.presheaf.map (homOfLE g).op (vec f h i) = vec f (g.trans h) i := by
  let κ : Over.mk (homOfLE (g.trans h)) ⟶ Over.mk (homOfLE h) := Over.homMk (homOfLE g)
  have e := ConcreteCategory.congr_hom ((inject f i).val.naturality κ.op) (1 : Γ(X,V))
  change gen f (g.trans h) i (X.presheaf.map (homOfLE g).op 1) = _ at e
  rw [map_one] at e
  exact e.symm

end SharpPeriods.AlgebraicBundle.Frame


end

/-! ## Scalar maps between unit sheaves -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Frame
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

variable {X : Scheme.{0}} {M : X.Modules} {U V W : X.Opens} {I : Type}

def scalar : (One U ⟶ One U) →+ Γ(X,U) where
  toFun φ := (φ.val.app (.op (Over.mk (𝟙 U)))).hom (1 : Γ(X,U))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem comp_scalar (φ ψ : One U ⟶ One U) : scalar (φ ≫ ψ) = scalar φ * scalar ψ := by
  let L : Γ(X,U) →ₗ[Γ(X,U)] Γ(X,U) := (ψ.val.app (.op (Over.mk (𝟙 U)))).hom
  change L (scalar φ) = scalar φ • L 1
  rw [← map_smul,smul_eq_mul,mul_one]

abbrev terminal (U : X.Opens) := Over.mk (𝟙 U)

def family (a : Γ(X,U)) : (One U).sections :=
  ⟨fun V => X.presheaf.map V.unop.hom.op a,by
    intro V W f
    change X.presheaf.map f.unop.left.op (X.presheaf.map V.unop.hom.op a) = X.presheaf.map W.unop.hom.op a
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp,f.unop.w]⟩

theorem scalar_bijective : Bijective (scalar (U := U)) := by
  let e := (One U).unitHomEquiv
  have he (φ : One U ⟶ One U) : scalar φ = (e φ).val (.op (terminal U)) := rfl
  constructor
  · intro φ ψ h
    rw [he,he] at h
    apply e.injective
    apply Subtype.ext
    funext W
    let ι : W.unop ⟶ terminal U := Over.homMk W.unop.hom
    rw [← (e φ).property ι.op,← (e ψ).property ι.op,h]
  · intro a
    refine ⟨e.symm (family a),?_⟩
    rw [he,Equiv.apply_symm_apply]
    change X.presheaf.map (𝟙 (.op U)) a = a
    rw [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply]

end SharpPeriods.AlgebraicBundle.Frame


end

/-! ## Comparison of the local rank with a finite generating family -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Frame
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

variable {X : Scheme.{0}} {M : X.Modules} {U V W : X.Opens} {I : Type}

def row {J : Type} (f : Triv M U I) (g : Free U J ⟶ Local M U) (i : I) (j : J) : Γ(X,U) :=
  scalar (SheafOfModules.ιFree j ≫ g ≫ proj f i)

theorem free_rank {J : Type} [Finite J] [Nontrivial Γ(X,U)] (f : Triv M U I)
    (g : Free U J ⟶ Local M U) [Epi g] : Finite I := by
  apply LinearIndependent.finite (R := Γ(X,U)) (f := row f g)
  apply linearIndependent_iff'.mpr
  intro s a h i hi
  choose b hb using fun j => scalar_bijective.2 (a j)
  have he : ∑ j ∈ s, proj f j ≫ b j = 0 := by
    apply (cancel_epi g).mp
    apply Sigma.hom_ext
    intro k
    change SheafOfModules.ιFree k ≫ g ≫ _ = SheafOfModules.ιFree k ≫ g ≫ 0
    apply scalar_bijective.1
    simp only [comp_zero,Preadditive.comp_sum,map_zero,map_sum,← Category.assoc]
    simp only [comp_scalar,hb]
    simpa only [row,← Category.assoc,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_comm] using congrFun h k
  have hb' := congrArg (fun z : Local M U ⟶ One U => inject f i ≫ z) he
  simp only [Preadditive.comp_sum,comp_zero] at hb'
  rw [Finset.sum_eq_single i] at hb'
  · simp only [← Category.assoc,inj_proj,↓reduceIte,Category.id_comp] at hb'
    rw [← hb,hb',map_zero]
  · intro j _ hn
    simp only [← Category.assoc,inj_proj,ite_eq_right hn.symm,zero_comp]
  exact fun hn => (hn hi).elim

theorem nontrivial {x : X} (hx : x ∈ U) : Nontrivial Γ(X,U) :=
  (X.presheaf.germ U x hx).hom.domain_nontrivial

end SharpPeriods.AlgebraicBundle.Frame


end

/-! ## Bases on a neighborhood of every point -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Frame
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

variable {X : Scheme.{0}} {M : X.Modules} {U V W : X.Opens} {I : Type}

/-- A frame gives bases of all sections on all smaller opens. -/
structure Basis (M : X.Modules) (U : X.Opens) where
  r : ℕ
  frame : ∀ {V : X.Opens}, V ≤ U → Module.Basis (Fin r) Γ(X,V) Γ(M,V)
  res : ∀ {V W : X.Opens} (h : V ≤ U) (k : W ≤ V) (i : Fin r),
    M.presheaf.map (homOfLE k).op (frame h i) = frame (k.trans h) i

def trivial [Fintype I] (f : Triv M U I) : Basis M U where
  r := Fintype.card I
  frame h := (basis f h).reindex (Fintype.equivFin I)
  res h k i := by
    rw [Module.Basis.reindex_apply,Module.Basis.reindex_apply,basis_eq,basis_eq,vec_res]

def Basis.restrict (E : Basis M U) (h : V ≤ U) : Basis M V where
  r := E.r
  frame k := E.frame (k.trans h)
  res k l i := E.res (k.trans h) l i

theorem local_basis (M : X.Modules) [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ Nonempty (Basis M U) := by
  obtain ⟨S,hS⟩ := SheafOfModules.IsLocallyFree.exists_isLocallyFreeData (M := M)
  obtain ⟨T,hT⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  obtain ⟨i,hi⟩ := covered S x
  obtain ⟨j,hj⟩ := covered T x
  let U := S.X i ⊓ T.X j
  have hx : x ∈ U := ⟨hi,hj⟩
  let _ := nontrivial hx
  let _ := hS.isIso i
  let _ := hT.isFiniteType j
  let f := restrictTriv (asIso (S.generators i).π) (show U ≤ S.X i from inf_le_left)
  obtain ⟨g,hg⟩ := restrictEpi (T.generators j).π (show U ≤ T.X j from inf_le_right)
  let _ := free_rank f g
  let _ := Fintype.ofFinite (S.generators i).I
  exact ⟨U,hx,⟨trivial f⟩⟩

end SharpPeriods.AlgebraicBundle.Frame
