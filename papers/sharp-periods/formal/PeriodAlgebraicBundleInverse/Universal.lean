module

public import PeriodAlgebraicBundleRestriction

@[expose] public section

/-! # Section maps attached to a sheaf morphism into a direct image -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleInverse

open AlgebraicBundle AlgebraicBundleRestriction CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry Schemes
variable {X Y : Schemes.Space} {M L : X.left.Modules} {N : Y.left.Modules}
    {f : X ⟶ Y} (p : N ⟶ forward (M := M) f) (q : N ⟶ forward (M := L) f)
    {U W : X.left.Opens} {V T : Y.left.Opens}

def at' (h : U≤f.left ⁻¹ᵁ V) : Γ(N,V) →+ Γ(M,U) := (Stalk.cut M h).comp (p.app V).hom
theorem at_top (s : Γ(N,V)) : at' p le_rfl s = p.app V s := by
  exact ConcreteCategory.congr_hom (M.presheaf.map_id (.op (f.left ⁻¹ᵁ V))) (p.app V s)
theorem at_smul (h : U≤f.left ⁻¹ᵁ V) (b : Γ(Y.left,V)) (s : Γ(N,V)) :
    at' p h (b • s) = f.left.appLE V U h b • at' p h s := by
  let g : Γ(N,V) →ₗ[Γ(Y.left,V)] Γ(forward (M := M) f,V) := (p.val.app (.op V)).hom
  have he : p.app V (b • s) = f.left.app V b • (show Γ(M,f.left ⁻¹ᵁ V) from p.app V s) := g.map_smul _ _
  exact (congrArg (Stalk.cut M h) he).trans (M.map_smul (homOfLE h) _ _)
theorem trans (i : W≤U) (j : U≤f.left ⁻¹ᵁ V) (s : Γ(N,V)) :
    Stalk.cut M i (at' p j s) = at' p (i.trans j) s :=
  ConcreteCategory.congr_hom (M.presheaf.map_comp (homOfLE j).op (homOfLE i).op).symm (p.app V s)
theorem narrow (i : U≤f.left ⁻¹ᵁ T) (j : T≤V) (h : U≤f.left ⁻¹ᵁ V) (s : Γ(N,V)) :
    at' p i (Stalk.cut N j s) = at' p h s := by
  let a : f.left ⁻¹ᵁ T ≤ f.left ⁻¹ᵁ V := fun _ hx => j hx
  have e : p.app T (Stalk.cut N j s) = at' p a s := RationalMorphism.restrict p j s
  exact (congrArg (Stalk.cut M i) e).trans (trans p _ _ s)
theorem post (b : M ⟶ L) (i : U ≤ f.left ⁻¹ᵁ V) (s : Γ(N,V)) :
    at' (p ≫ (Scheme.Modules.pushforward f.left).map b) i s = b.app U (at' p i s) :=
  (RationalMorphism.restrict b i (p.app V s)).symm

end SharpPeriods.AlgebraicBundleInverse


end

/-! ## Universal factorization on matching local bases -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleInverse

open AlgebraicBundle AlgebraicBundleRestriction CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry Schemes
variable {X Y : Schemes.Space} {M L : X.left.Modules} {N : Y.left.Modules}
    {f : X ⟶ Y} (p : N ⟶ forward (M := M) f) (q : N ⟶ forward (M := L) f)
    {U W : X.left.Opens} {V T : Y.left.Opens}

structure Patch where
  source : X.left.Opens
  target : Y.left.Opens
  into : source≤f.left ⁻¹ᵁ target
  section_ : Frame.Basis N target
  basis : ∀ {W : X.left.Opens}, W≤source → Module.Basis (Fin section_.r) Γ(X.left,W) Γ(M,W)
  image : ∀ {W : X.left.Opens} (h : W≤source) j,basis h j=at' p (h.trans into) (section_.frame le_rfl j)
def Covers := ∀ x : X.left,∃ a : Patch p,x∈a.source
def Compatible {U : X.left.Opens} (g : Γ(M,U) →ₗ[Γ(X.left,U)] Γ(L,U)) :=
  ∀ (V : Y.left.Opens) (h : U≤f.left ⁻¹ᵁ V) (s : Γ(N,V)),g (at' p h s)=at' q h s
variable {p}
namespace Patch
variable (a : Patch p) (h : U≤a.source)
def out := (a.basis h).constr Γ(X.left,U) fun j => at' q (h.trans a.into) (a.section_.frame le_rfl j)
theorem initial (j) :
    out q a h (at' p (h.trans a.into) (a.section_.frame le_rfl j)) = at' q (h.trans a.into) (a.section_.frame le_rfl j) := by
  rw [← a.image h];exact Module.Basis.constr_basis _ _ _ _
theorem compatible : Compatible p q (out q a h) := by
  intro V u s
  let T := V ⊓ a.target
  have e : U≤f.left ⁻¹ᵁ T := fun _ hx => ⟨u hx,(h.trans a.into) hx⟩
  let v := Stalk.cut N (show T≤V from inf_le_left) s
  let b := a.section_.frame (show T≤a.target from inf_le_right)
  have hh (j) : out q a h (at' p e (b j)) = at' q e (b j) := by
    have hv : b j = Stalk.cut N (show T≤a.target from inf_le_right) (a.section_.frame le_rfl j) :=
      (a.section_.res _ _ _).symm
    rw [hv,narrow p e _ (h.trans a.into),narrow q e _ (h.trans a.into),initial]
  rw [← narrow p e inf_le_left u,← narrow q e inf_le_left u]
  change out q a h (at' p e v) = at' q e v
  rw [← b.sum_repr v]
  simp only [map_sum,at_smul,map_smul,hh]
theorem unique (g : Γ(M,U) →ₗ[Γ(X.left,U)] Γ(L,U)) (hg : Compatible p q g) : g=out q a h := by
  apply (a.basis h).ext
  intro j;rw [a.image,hg,initial]
theorem coincide (b : Patch p) (e : U≤b.source) : out q a h = out q b e :=
  unique q b e _ (compatible q a h)
theorem cut (i : W≤U) (s : Γ(M,U)) :
    Stalk.cut L i (out q a h s) = out q a (i.trans h) (Stalk.cut M i s) := by
  have hj (j) : Stalk.cut L i (out q a h (a.basis h j)) = out q a (i.trans h) (Stalk.cut M i (a.basis h j)) := by
    rw [a.image,initial,trans,trans,initial]
  have hc (c : Γ(X.left,U)) (j) :
      Stalk.cut L i (out q a h (c • a.basis h j)) = out q a (i.trans h) (Stalk.cut M i (c • a.basis h j)) := by
    rw [map_smul,show Stalk.cut M i _ = Stalk.cutRing i c • Stalk.cut M i (a.basis h j) from M.map_smul (homOfLE i) _ _,
      show Stalk.cut L i _ = Stalk.cutRing i c • Stalk.cut L i (out q a h (a.basis h j)) from L.map_smul (homOfLE i) _ _,
      map_smul,hj]
  rw [← (a.basis h).sum_repr s];simp only [map_sum,hc]
end Patch

end SharpPeriods.AlgebraicBundleInverse


end

/-! ## Gluing the unique factorization over open covers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleInverse

open AlgebraicBundle AlgebraicBundleRestriction CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry Schemes
variable {X Y : Schemes.Space} {M L : X.left.Modules} {N : Y.left.Modules}
    {f : X ⟶ Y} (p : N ⟶ forward (M := M) f) (q : N ⟶ forward (M := L) f)
    {U W : X.left.Opens} {V T : Y.left.Opens}

theorem compound (i : W≤U) {Z : X.left.Opens} (j : Z≤W) (s : Γ(M,U)) :
    Stalk.cut M j (Stalk.cut M i s)=Stalk.cut M (j.trans i) s :=
  ConcreteCategory.congr_hom (M.presheaf.map_comp (homOfLE i).op (homOfLE j).op).symm s
theorem multiply (i : W≤U) (c : Γ(X.left,U)) (s : Γ(M,U)) :
    Stalk.cut M i (c • s) = Stalk.cutRing i c • Stalk.cut M i s := M.map_smul (homOfLE i) _ _
def Value (s : Γ(M,U)) (t : Γ(L,U)) :=
  ∀ (a : Patch p) (T : X.left.Opens) (h : T≤a.source) (i : T≤U),
    Stalk.cut L i t = Patch.out q a h (Stalk.cut M i s)
variable {p q}
namespace Value
variable {s s' : Γ(M,U)} {t t' : Γ(L,U)} (h : Value p q s t)
include h
theorem add (k : Value p q s' t') : Value p q (s+s') (t+t') := by
  intro a T e i;rw [map_add,map_add,map_add,h a T e i,k a T e i]
theorem smul (c : Γ(X.left,U)) : Value p q (c • s) (c • t) := by
  intro a T e i;rw [multiply,multiply,map_smul,h a T e i]
theorem cut (i : W ≤ U) : Value p q (Stalk.cut M i s) (Stalk.cut L i t) := by
  intro a T e j;rw [compound,compound,h a T e (j.trans i)]
theorem unique (e : Covers p) (k : Value p q s t') : t=t' := by
  choose a ha using fun x : U => e x.val
  let T := fun x => (a x).source ⊓ U
  refine (RationalMorphism.sheaf L).eq_of_locally_eq' T U (fun _ => homOfLE inf_le_right)
    (RationalMorphism.covers T (fun x => ⟨ha x,x.prop⟩)) t t' fun x => ?_
  exact (h (a x) (T x) inf_le_left inf_le_right).trans (k (a x) (T x) inf_le_left inf_le_right).symm
end Value
variable (q) (e : Covers p)
include e in
theorem exists_value (s : Γ(M,U)) : ∃ t,Value p q s t := by
  choose a ha using fun x : U => e x.val
  let T := fun x => (a x).source ⊓ U
  have he (x) : T x ≤ (a x).source := inf_le_left
  have hu (x) : T x≤U := inf_le_right
  let w (x : U) := Patch.out q (a x) (he x) (Stalk.cut M (hu x) s)
  have hc : L.presheaf.IsCompatible T w := by
    intro x y
    change Stalk.cut L (show T x ⊓ T y ≤ T x from inf_le_left) (w x) =
      Stalk.cut L (show T x ⊓ T y ≤ T y from inf_le_right) (w y)
    simp only [w,Patch.cut,compound]
    rw [Patch.coincide q (a x) _ (a y) (inf_le_right.trans (he y))]
  obtain ⟨t,ht,_⟩ := (RationalMorphism.sheaf L).existsUnique_gluing' T U (fun x => homOfLE (hu x))
    (RationalMorphism.covers T (fun x => ⟨ha x,x.prop⟩)) w hc
  refine ⟨t,fun b R j i => ?_⟩
  let u : R → U := fun x => ⟨x.val,i x.prop⟩
  let V := fun x => T (u x) ⊓ R
  have h₁ (x) : V x ≤ T (u x) := inf_le_left
  have h₂ (x) : V x ≤ R := inf_le_right
  refine (RationalMorphism.sheaf L).eq_of_locally_eq' V R (fun x => homOfLE (h₂ x))
    (RationalMorphism.covers V (fun x => ⟨⟨ha (u x),i x.prop⟩,x.prop⟩)) _ _ fun x => ?_
  change Stalk.cut L (h₂ x) (Stalk.cut L i t) = Stalk.cut L (h₂ x) (Patch.out q b j _)
  rw [compound,← compound (hu (u x)) (h₁ x),show Stalk.cut L _ t = w (u x) from ht (u x)]
  simp only [w,Patch.cut,compound]
  rw [Patch.coincide q (a (u x)) _ b ((h₂ x).trans j)]

end SharpPeriods.AlgebraicBundleInverse


end

/-! ## The categorical pullback determined by matching local frames -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleInverse

open AlgebraicBundle AlgebraicBundleRestriction CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry Schemes
variable {X Y : Schemes.Space} {M L : X.left.Modules} {N : Y.left.Modules}
    {f : X ⟶ Y} (p : N ⟶ forward (M := M) f) (q : N ⟶ forward (M := L) f)
    {U W : X.left.Opens} {V T : Y.left.Opens}

variable {p} (h : Covers p)
def assign (U : X.left.Opens) : Γ(M,U) →ₗ[Γ(X.left,U)] Γ(L,U) where
  toFun s := (exists_value q h s).choose
  map_add' a b := (exists_value q h _).choose_spec.unique h
    ((exists_value q h a).choose_spec.add (exists_value q h b).choose_spec)
  map_smul' c a := (exists_value q h _).choose_spec.unique h ((exists_value q h a).choose_spec.smul c)
theorem assigned (s : Γ(M,U)) : Value p q s (assign q h U s) := (exists_value q h s).choose_spec
def factor : M ⟶ L := assemble (assign q h) (fun i s =>
  (assigned q h _).unique h ((assigned q h s).cut i))
theorem evaluate (i : U≤f.left ⁻¹ᵁ V) (s : Γ(N,V)) :
    (factor q h).app U (at' p i s) = at' q i s := by
  apply (assigned q h _).unique h
  intro a W t j;rw [trans,trans,Patch.compatible q a t]
theorem lift : p ≫ (Scheme.Modules.pushforward f.left).map (factor q h) = q := by
  refine Scheme.Modules.hom_ext _ _ fun V => ?_
  ext v
  exact (at_top _ v).symm.trans ((post p _ _ v).trans ((evaluate q h _ v).trans (at_top q v)))
theorem unique (b : M ⟶ L) (eq : p ≫ (Scheme.Modules.pushforward f.left).map b=q) : b=factor q h := by
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext s
  refine (Value.unique ?_ h (assigned q h s))
  intro a W t i
  have e : Compatible p q (RationalMorphism.sections b W) := by
    intro V e v;rw [← eq,post];rfl
  rw [← Patch.unique q a t _ e]
  exact (RationalMorphism.restrict b i s).symm
include h in
theorem universal : ∃! b : M ⟶ L,p ≫ (Scheme.Modules.pushforward f.left).map b=q :=
  ⟨factor q h,lift q h,unique q h⟩

abbrev adjoint (p : N ⟶ forward (M := M) f) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f.left).homEquiv _ _).symm p
include h in
theorem iso : IsIso (adjoint p) := by
  let a := Scheme.Modules.pullbackPushforwardAdjunction f.left
  let S := (Scheme.Modules.pullback f.left).obj N
  have hp : a.homEquiv N M (adjoint p) = p := Equiv.apply_symm_apply _ _
  obtain ⟨b,hb,_⟩ := universal (a.homEquiv N S (𝟙 S)) h
  have e : adjoint p ≫ b=𝟙 S := by
    apply (a.homEquiv N S).injective
    rw [a.homEquiv_naturality_right,hp,hb]
  have e' : b ≫ adjoint p = 𝟙 M := by
    refine (universal p h).unique ?_ ?_
    · rw [Functor.map_comp,← Category.assoc,hb,← a.homEquiv_naturality_right,Category.id_comp,hp]
    · rw [CategoryTheory.Functor.map_id,Category.comp_id]
  exact ⟨b,e,e'⟩

end SharpPeriods.AlgebraicBundleInverse
