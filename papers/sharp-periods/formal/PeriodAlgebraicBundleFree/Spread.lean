module

public import PeriodAlgebraicBundleFree.Matrix

@[expose] public section

/-! # Finite equations expressing a trivialization of a presentation -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundleFree.Presented

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {I J K : Type} [Fintype I] [Fintype K]

def first (a : K → I → R) (b : I → K → R) (k l : K) :=
  (∑ i, a k i * b i l) - if k = l then 1 else 0

def second (c : J → I → R) (b : I → K → R) (j : J) (k : K) := ∑ i, c j i * b i k

def third (v : I → M) (a : K → I → R) (b : I → K → R) (i : I) :=
  (∑ k, b i k • ∑ j, a k j • v j) - v i

structure Equations (c : J → I → R) (v : I → M) (a : K → I → R) (b : I → K → R) : Prop where
  left : ∀ k l, first a b k l = 0
  annihilate : ∀ j k, second c b j k = 0
  right : ∀ i, third v a b i = 0

theorem equations (e : Module.Basis K R M) (v : I → M) (c : J → I → R)
    (hv : Submodule.span R (range v) = ⊤) (hc : ∀ j, ∑ i, c j i • v i = 0) :
    ∃ (a : K → I → R) (b : I → K → R), Equations c v a b := by
  have h (k) : ∃ a : I → R, ∑ i, a i • v i = e k :=
    (Submodule.mem_span_range_iff_exists_fun R).mp (hv.symm ▸ Submodule.mem_top)
  choose a ha using h
  let b := fun i k => (e.coord k) (v i)
  refine ⟨a,b,?_,?_,?_⟩
  · intro k l
    have he := congrArg (e.coord l) (ha k)
    refine sub_eq_zero.mpr ?_
    simpa [b,map_sum,map_smul,Module.Basis.coord_apply,Finsupp.single_apply] using he
  · intro j k
    have he := congrArg (e.coord k) (hc j)
    simpa only [second,b,map_sum,map_smul,smul_eq_mul,map_zero] using he
  intro i
  simp only [third,ha,sub_eq_zero]
  exact e.sum_repr (v i)

variable {S N : Type} [CommRing S] [AddCommGroup N] [Module S N]
    (f : R →+* S) (g : M →+ N) (hg : ∀ a b, g (a • b) = f a • g b)

def carry (p : K → I → R) := fun k i => f (p k i)

omit [Fintype K] in
theorem carry_first (a : K → I → R) (b : I → K → R) (k l : K) :
    first (carry f a) (carry f b) k l = f (first a b k l) := by
  simp only [first,carry,map_sum,map_mul,map_sub]
  split <;> simp

omit [Fintype K] in
theorem carry_second (c : J → I → R) (b : I → K → R) (j : J) (k : K) :
    second (carry f c) (carry f b) j k = f (second c b j k) := by
  simp only [second,carry,map_sum,map_mul]

include hg in
theorem carry_third (v : I → M) (a : K → I → R) (b : I → K → R) (i : I) :
    third (g ∘ v) (carry f a) (carry f b) i = g (third v a b i) := by
  simp only [third,carry,comp_apply,map_sub,map_sum,hg]

end SharpPeriods.AlgebraicBundleFree.Presented


end

/-! ## Descent of finitely many equalities of germs to sections -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundleFree.Presented

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry
variable {X : Scheme.{0}} (M : X.Modules) (x : X) {U V W : X.Opens}

theorem cut_cut (h : V ≤ U) (k : W ≤ V) (a : Γ(M,U)) :
    Stalk.cut M k (Stalk.cut M h a) = Stalk.cut M (k.trans h) a :=
  (M.presheaf.map_comp_apply (homOfLE h).op (homOfLE k).op a).symm

theorem cut_scalar (h : V ≤ U) (k : W ≤ V) (a : Γ(X,U)) :
    Stalk.cutRing k (Stalk.cutRing h a) = Stalk.cutRing (k.trans h) a :=
  (X.presheaf.map_comp_apply (homOfLE h).op (homOfLE k).op a).symm

theorem cut_smul (h : V ≤ U) (a : Γ(X,U)) (b : Γ(M,U)) :
    Stalk.cut M h (a • b) = Stalk.cutRing h a • Stalk.cut M h b :=
  M.map_smul (homOfLE h) a b

theorem vanish (h : x ∈ U) {I J : Type} [Fintype I] [Fintype J]
    (a : I → Γ(X,U)) (b : J → Γ(M,U))
    (ha : ∀ i, Stalk.scalar x h (a i) = 0) (hb : ∀ j, Stalk.germ M x h (b j) = 0) :
    ∃ (V : X.Opens) (k : V ≤ U), x ∈ V ∧ (∀ i, Stalk.cutRing k (a i) = 0) ∧ (∀ j, Stalk.cut M k (b j) = 0) := by
  have ea (i) : ∃ (V : X.Opens) (k : V ≤ U), x ∈ V ∧ Stalk.cutRing k (a i) = 0 := by
    obtain ⟨V,hv,u,v,e⟩ := X.presheaf.germ_eq x h h (a i) 0 ((ha i).trans (map_zero _).symm)
    exact ⟨V,leOfHom u,hv,e.trans (map_zero _)⟩
  choose A aU ha' ea' using ea
  choose B bU hb' eb' using fun j => Stalk.null M x h (hb j)
  let V := U ⊓ (⨅ i,A i) ⊓ ⨅ j,B j
  let hu : V ≤ U := inf_le_left.trans inf_le_left
  have hv : x ∈ V := by
    refine ⟨⟨h,?_⟩,?_⟩
    · change x ∈ (↑(⨅ i,A i) : Set X)
      rw [TopologicalSpace.Opens.coe_iInf]
      exact mem_iInter.mpr ha'
    change x ∈ (↑(⨅ j,B j) : Set X)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact mem_iInter.mpr hb'
  refine ⟨V,hu,hv,fun i => ?_,fun j => ?_⟩
  · have hi : V ≤ A i := (inf_le_left.trans inf_le_right).trans (iInf_le _ i)
    rw [← cut_scalar (aU i) hi,ea',map_zero]
  have hj : V ≤ B j := inf_le_right.trans (iInf_le _ j)
  rw [← cut_cut M (bU j) hj,eb',map_zero]

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem shrink (h : x ∈ U) (c : J → I → Γ(X,U)) (v : I → Γ(M,U)) (a : K → I → Γ(X,U)) (b : I → K → Γ(X,U))
    (e : Equations (carry (Stalk.scalar x h) c) (Stalk.germ M x h ∘ v)
      (carry (Stalk.scalar x h) a) (carry (Stalk.scalar x h) b)) :
    ∃ (V : X.Opens) (k : V ≤ U), x ∈ V ∧ Equations (carry (Stalk.cutRing k) c)
      (Stalk.cut M k ∘ v) (carry (Stalk.cutRing k) a) (carry (Stalk.cutRing k) b) := by
  let p : (K × K) ⊕ (J × K) → Γ(X,U) :=
    Sum.elim (fun s => first a b s.1 s.2) (fun s => second c b s.1 s.2)
  have ep : ∀ i, Stalk.scalar x h (p i) = 0 := by
    rintro (⟨i,j⟩|⟨i,j⟩)
    · exact (carry_first _ _ _ _ _).symm.trans (e.left i j)
    exact (carry_second _ _ _ _ _).symm.trans (e.annihilate i j)
  have eq := fun i => (carry_third _ _ (Stalk.germ_smul M x h) v a b i).symm.trans (e.right i)
  obtain ⟨V,k,hv,hp,hq⟩ := vanish M x h p _ ep eq
  refine ⟨V,k,hv,?_,?_,?_⟩
  · intro i j
    exact (carry_first _ _ _ _ _).trans (hp (.inl (i,j)))
  · intro i j
    exact (carry_second _ _ _ _ _).trans (hp (.inr (i,j)))
  intro i
  exact (carry_third _ _ (cut_smul M k) v a b i).trans (hq i)

end SharpPeriods.AlgebraicBundleFree.Presented


end

/-! ## Local triviality from a free stalk of a finite presentation -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundleFree.Presented

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry
variable {X : Scheme.{0}} {M : X.Modules} (x : X) {U V W : X.Opens}
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem spread (h : x ∈ U) (c : J → I → Γ(X,U)) (v : I → Γ(M,U))
    (a : K → I → Stalk.ring x) (b : I → K → Stalk.ring x)
    (e : Equations (carry (Stalk.scalar x h) c) (Stalk.germ M x h ∘ v) a b) :
    ∃ (V : X.Opens) (k : V ≤ U), x ∈ V ∧ ∃ (α : K → I → Γ(X,V)) (β : I → K → Γ(X,V)),
      Equations (carry (Stalk.cutRing k) c) (Stalk.cut M k ∘ v) α β := by
  let z : (K × I) ⊕ (I × K) → Stalk.ring x := Sum.elim (fun p => a p.1 p.2) (fun p => b p.1 p.2)
  obtain ⟨P,i,hp,w,hw⟩ := Stalk.coefficients x h z
  let A := fun k i => w (.inl (k,i))
  let B := fun i k => w (.inr (i,k))
  let C := carry (Stalk.cutRing i) c
  let L := Stalk.cut M i ∘ v
  have hA : carry (Stalk.scalar x hp) A = a := funext fun k => funext fun j => hw (.inl (k,j))
  have hB : carry (Stalk.scalar x hp) B = b := funext fun j => funext fun k => hw (.inr (j,k))
  have hC : carry (Stalk.scalar x hp) C = carry (Stalk.scalar x h) c :=
    funext fun _ => funext fun _ => Stalk.scalar_cut x i hp _
  have hL : Stalk.germ M x hp ∘ L = Stalk.germ M x h ∘ v :=
    funext fun _ => Stalk.germ_cut M x i hp _
  obtain ⟨V,k,hv,ek⟩ := shrink M x hp C L A B (by rw [hA,hB,hC,hL]; exact e)
  have kC : carry (Stalk.cutRing k) C = carry (Stalk.cutRing (k.trans i)) c :=
    funext fun _ => funext fun _ => cut_scalar i k _
  have kL : Stalk.cut M k ∘ L = Stalk.cut M (k.trans i) ∘ v := funext fun _ => cut_cut M i k _
  rw [kC,kL] at ek
  exact ⟨V,k.trans i,hv,_,_,ek⟩

variable (P : (Frame.Local M U).Presentation) [Fintype P.generators.I] [Fintype P.relations.I]
    (h : V ≤ U) (a : K → P.generators.I → Γ(X,V)) (b : P.generators.I → K → Γ(X,V))

omit [Fintype P.relations.I] in
theorem trivialize (e : Equations (Site.entries (Site.shrinkRel h (Site.rel P)))
    (Site.generator (Site.shrinkGen h (Site.gen P))) a b) : Nonempty (Frame.Triv M V K) := by
  obtain ⟨A,hA⟩ := Site.matrix a
  obtain ⟨B,hB⟩ := Site.matrix b
  let g := Site.shrinkGen h (Site.gen P)
  let f := Site.shrinkRel h (Site.rel P)
  have h₁ : A ≫ B = 𝟙 _ := by
    refine Site.entries_injective fun k l => ?_
    simp only [Site.entries_comp,Site.entries_id,hA,hB]
    exact sub_eq_zero.mp (e.left k l)
  have h₂ : f ≫ B = 0 := by
    refine Site.entries_injective fun j k => ?_
    simp only [Site.entries_comp,Site.entries_zero,hB]
    exact e.annihilate j k
  have h₃ : B ≫ A ≫ g = g := by
    refine Site.gen_injective fun i => ?_
    simp only [Site.gen_comp,hA,hB]
    exact sub_eq_zero.mp (e.right i)
  obtain ⟨C,hC⟩ := Site.descend h P B h₂
  change g ≫ C = B at hC
  refine ⟨{ hom := A ≫ g, inv := C, hom_inv_id := by rw [Category.assoc,hC,h₁], inv_hom_id := ?_ }⟩
  apply (cancel_epi g).mp
  rw [← Category.assoc,hC,h₃,Category.comp_id]

include P in
theorem neighborhood (hx : x ∈ U) (E : Module.Basis K (Stalk.ring x) (Stalk.space M x)) :
    ∃ V : X.Opens, x ∈ V ∧ Nonempty (Frame.Triv M V K) := by
  let c := Site.entries (Site.rel P)
  let v := Site.generator (Site.gen P)
  have hc (j) : ∑ i, c j i • v i = 0 := by
    rw [← Site.gen_comp,Site.rel_gen,Site.gen_zero]
  have he (j) : ∑ i, carry (Stalk.scalar x hx) c j i • (Stalk.germ M x hx ∘ v) i = 0 := by
    simpa only [carry,comp_apply,map_sum,Stalk.germ_smul,map_zero] using congrArg (Stalk.germ M x hx) (hc j)
  obtain ⟨A,B,e⟩ := equations E _ _ (Site.spans (Site.gen P) x hx) he
  obtain ⟨V,k,hv,a,b,E⟩ := spread x hx c v A B e
  have ec : Site.entries (Site.shrinkRel k (Site.rel P)) = carry (Stalk.cutRing k) c :=
    funext fun j => funext fun i => Site.entries_shrink k (Site.rel P) j i
  have eg : Site.generator (Site.shrinkGen k (Site.gen P)) = Stalk.cut M k ∘ v :=
    funext fun i => Site.generator_shrink k (Site.gen P) i
  exact ⟨V,hv,trivialize P k a b (by rwa [ec,eg])⟩

end SharpPeriods.AlgebraicBundleFree.Presented


end

/-! ## Local freeness on the entire scheme -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundleFree

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicBundle
open scoped AlgebraicGeometry

variable {X : Scheme.{0}} (M : X.Modules)

theorem finite_type [SheafOfModules.IsFinitePresentation M] : SheafOfModules.IsFiniteType M := by
  obtain ⟨S,hS⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData M
  exact ⟨S.localGeneratorsData,⟨fun i => (hS.isFinite_presentation i).isFiniteType_generators⟩⟩

theorem trivial_near [SheafOfModules.IsFinitePresentation M] (x : X)
    [Module.Free (Stalk.ring x) (Stalk.space M x)] :
    ∃ (U : X.Opens) (r : ℕ), x ∈ U ∧ Nonempty (Frame.Triv M U (Fin r)) := by
  obtain ⟨S,hS⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData M
  obtain ⟨i,hi⟩ := Frame.covered S.localGeneratorsData x
  let P := S.presentation i
  let _ := hS.isFinite_presentation i
  let _ := Fintype.ofFinite P.generators.I
  let _ := Fintype.ofFinite P.relations.I
  let _ := finite_type M
  let _ := Site.finite (M := M) x
  let e := Module.Free.chooseBasis (Stalk.ring x) (Stalk.space M x)
  let f := Fintype.equivFin (Module.Free.ChooseBasisIndex (Stalk.ring x) (Stalk.space M x))
  obtain ⟨V,hv,h⟩ := Presented.neighborhood x P hi (e.reindex f)
  exact ⟨V,_,hv,h⟩

theorem of_cover (hc : ∀ x : X, ∃ (U : X.Opens) (r : ℕ), x ∈ U ∧ Nonempty (Frame.Triv M U (Fin r))) :
    SheafOfModules.IsLocallyFree M := by
  choose U r hU t using hc
  let e := fun x => (t x).some
  let G (x : X) : (Frame.Local M (U x)).GeneratingSections :=
    { I := Fin (r x)
      s := (Frame.Local M (U x)).freeHomEquiv (e x).hom
      epi := by rw [Equiv.symm_apply_apply]; infer_instance }
  let q : SheafOfModules.LocalGeneratorsData M :=
    { I := X
      X := U
      generators := G
      coversTop := by
        intro V x hx
        refine ⟨V ⊓ U x,homOfLE inf_le_left,?_,hx,hU x⟩
        exact (Sieve.mem_ofObjects_iff U _).mpr ⟨x,⟨homOfLE inf_le_right⟩⟩ }
  refine ⟨q,⟨fun x => ?_⟩⟩
  have he : (G x).π = (e x).hom := Equiv.symm_apply_apply _ _
  change IsIso (G x).π
  rw [he]
  infer_instance

variable {Y : Schemes.Space} [Smooth Y.hom] {N : Y.left.Modules} [SheafOfModules.IsFinitePresentation N]

theorem coherent (F : Connection N) : SheafOfModules.IsLocallyFree N := by
  apply of_cover N
  intro x
  obtain ⟨p,hp⟩ := specializes (X := Y) x
  let _ := finite_type N
  let _ := Site.finite (M := N) p.center
  let _ := Stalks.locally F p
  obtain ⟨U,r,hu,t⟩ := trivial_near N p.center
  exact ⟨U,r,hp.mem_open U.isOpen hu,t⟩

end SharpPeriods.AlgebraicBundleFree
