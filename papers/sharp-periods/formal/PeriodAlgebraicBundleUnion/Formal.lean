module

public import PeriodAlgebraicBundleRelative.Forms
public import PeriodFormalUnion.Support
public import PeriodAlgebraicBundleOrdinary
public import PeriodAlgebraicBundleCut.Forms
public import PeriodThickening.Cofinal
public import PeriodCochains.Mayer

@[expose] public section

/-! # Completed relative Kähler complexes as complexes of vector spaces -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleUnion
open AlgebraicBundleLine AlgebraicBundleGM DeRham
namespace Formal
variable (K : Type) [CommRing K] [Algebra ℂ K]
    {A B C : Type} [CommRing A] [Algebra ℂ A] [Algebra K A] [IsScalarTower ℂ K A]
    [CommRing B] [Algebra ℂ B] [Algebra K B] [IsScalarTower ℂ K B]
    [CommRing C] [Algebra ℂ C] [Algebra K C] [IsScalarTower ℂ K C]
    (I : Ideal A) {J : Ideal B} {L : Ideal C}

abbrev Forms := ∀ n,Completed K I n
abbrev scalar : Module ℂ (Forms K I) := inferInstance
attribute [local instance] scalar
def derivative : Module.End ℂ (Forms K I) where
  toFun v k := match k with
    | 0 => 0
    | k+1 => differentiate K I k (v k)
  map_add' u v := by
    funext k
    cases k
    · exact (zero_add _).symm
    exact map_add (differentiate K I _) _ _
  map_smul' b v := by
    funext k
    cases k with
    | zero => exact (smul_zero b : b • (0 : Completed K I 0) = 0).symm
    | succ k =>
      change differentiate K I k (b • v k) = b • differentiate K I k (v k)
      rw [← IsScalarTower.algebraMap_smul A b,IsScalarTower.algebraMap_apply ℂ K A,
        constant_scale,← IsScalarTower.algebraMap_apply ℂ K A,IsScalarTower.algebraMap_smul]

theorem sq (v : Forms K I) : derivative K I (derivative K I v) = 0 := by
  funext k
  obtain _|_|k := k
  · rfl
  · exact map_zero (differentiate K I 0)
  exact differentiate_squared (v k)
abbrev total : System := unmarked (derivative K I) (sq K I)
variable {K I} (f : A →ₐ[K] B) (h : I ≤ J.comap f)
def linear : Forms K I →ₗ[ℂ] Forms K J where
  toFun u n := transfer f h n (u n)
  map_add' u v := funext fun n => map_add _ _ _
  map_smul' b u := by
    funext n
    change transfer f h n (b • u n) = b • transfer f h n (u n)
    rw [← IsScalarTower.algebraMap_smul A b,transfer_scale,IsScalarTower.algebraMap_apply ℂ K A,
      AlgHom.commutes,← IsScalarTower.algebraMap_apply ℂ K B,IsScalarTower.algebraMap_smul]
def morph : Map (total K I) (total K J) where
  f := linear f h
  chain x := by
    funext n
    cases n with
    | zero => exact (map_zero (transfer f h 0)).symm
    | succ n => exact (DeRham.commute f h (x n)).symm

theorem comp (g : B →ₐ[K] C) (hg : J ≤ L.comap g) (he : I ≤ L.comap (g.comp f)) (x) :
    (morph (g.comp f) he).f x = (morph g hg).f ((morph f h).f x) :=
  funext fun n => transfer_comp f h g hg he (x n)
end Formal
end SharpPeriods.AlgebraicBundleUnion


end

/-! ## Reading formal classes on an ordinary algebra -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleUnion
open AlgebraicBundleLine AlgebraicBundleGM DeRham
namespace Formal
variable (K : Type) [CommRing K] [Algebra ℂ K]
    {A B C : Type} [CommRing A] [Algebra ℂ A] [Algebra K A] [IsScalarTower ℂ K A]
    [CommRing B] [Algebra ℂ B] [Algebra K B] [IsScalarTower ℂ K B]
    [CommRing C] [Algebra ℂ C] [Algebra K C] [IsScalarTower ℂ K C]
    (I : Ideal A) {J : Ideal B} {L : Ideal C}

variable {K I}
abbrev plain := AlgebraicBundleRelative.total K B
section Forget
omit [Algebra ℂ K] [Algebra ℂ B] [IsScalarTower ℂ K B]
abbrev Of (n : ℕ) := AdicCompletion.of (⊥:Ideal B) (Omega K B n)
theorem of_bijective (n : ℕ) : Bijective (Of (K:=K) (B:=B) n) := by
  constructor
  · intro x y he
    have h := Adic.of (⊥:Ideal B) 1 x
    change Adic.Lifts _ 1 (Of _ x) x at h
    rw [he] at h
    exact AlgebraicBundleCech.unique_lift rfl h (Adic.of _ _ _)
  exact fun x => ⟨_,AlgebraicBundleOrdinary.recover rfl (Adic.lifts _ 1 x)⟩

def extract (n : ℕ) := (LinearEquiv.ofBijective (Of (K:=K) (B:=B) n) (of_bijective n)).symm
theorem see {n : ℕ} {u : Completed K (⊥:Ideal B) n} {w : Omega K B n} (hw : Adic.Lifts _ 1 u w) :
    extract n u = w := by
  rw [← AlgebraicBundleOrdinary.recover rfl hw]
  exact (extract n).apply_symm_apply w

end Forget
attribute [local instance] AlgebraicBundleRelative.scalar scalar
def decode : Map (total K (⊥:Ideal B)) (AlgebraicBundleRelative.total K B) where
  f := { toFun := fun x n => extract n (x n)
         map_add' := fun x y => funext fun n => map_add (extract n) _ _
         map_smul' := fun c x => funext fun n => ((extract n).toLinearMap.restrictScalars ℂ).map_smul c (x n) }
  chain x := by
    funext n
    cases n with
    | zero => exact (map_zero (extract 0)).symm
    | succ n =>
      let h := Adic.lifts _ 2 (x n)
      change d K B n (extract _ _) = extract _ (differentiate K _ n _)
      rw [see (h.lower one_le_two),see (d_lift h)]
theorem decoded : Bijective (decode (K:=K) (B:=B)).h := by
  apply Map.bijective
  exact ⟨fun x y h => funext fun n => (extract n).injective (congrFun h n),
    fun x => ⟨fun n => (extract n).symm (x n),funext fun n => (extract n).apply_symm_apply _⟩⟩
variable (f : A →ₐ[K] B)
abbrev killed := (⊥:Ideal B).comap f
variable (h : I≤killed f)
def read := decode.comp (morph f h)
theorem read_lift (x : (total K I).E) {n : ℕ} {w : Omega K A n} (a : Adic.Lifts I 1 (x n) w) :
    (read f h).f x n = pull f n w := see (pull_lift f h a)
theorem read_eq (x : (total K I).E) (n : ℕ) :
    (read f h).f x n = pull f n (Adic.approx I 1 (x n)) := read_lift f h x (Adic.lifts _ _ _)
theorem read_comp (g : B →ₐ[K] C) (he : I≤killed (g.comp f)) (x) :
    (read (g.comp f) he).f x = (AlgebraicBundleRelative.morph g).f ((read f h).f x) := by
  funext n
  change _=pull g n ((read f h).f x n)
  rw [read_eq,read_eq,pull_comp]
theorem read_transfer (g : B →ₐ[K] C) (he : I≤killed (g.comp f)) (l : I≤J.comap f) (r : J≤killed g) (x) :
    (read (g.comp f) he).f x = (read g r).f ((morph f l).f x) := by
  funext n
  rw [read_eq,pull_comp]
  exact (read_lift g r ((morph f l).f x) (pull_lift f l (Adic.lifts I 1 (x n)))).symm
end Formal
end SharpPeriods.AlgebraicBundleUnion


end

/-! ## Poincaré comparison for a smooth reduction -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleUnion
open AlgebraicBundleLine AlgebraicBundleGM DeRham
namespace Formal
variable (K : Type) [CommRing K] [Algebra ℂ K]
    {A B C : Type} [CommRing A] [Algebra ℂ A] [Algebra K A] [IsScalarTower ℂ K A]
    [CommRing B] [Algebra ℂ B] [Algebra K B] [IsScalarTower ℂ K B]
    [CommRing C] [Algebra ℂ C] [Algebra K C] [IsScalarTower ℂ K C]
    (I : Ideal A) {J : Ideal B} {L : Ideal C}

theorem descent {P Q : System} (p : Map P Q) (hp : Surjective p.f)
    (hk : ∀x,p.f x=0 → P.d x = 0 → ∃y,p.f y=0 ∧ P.d y=x) : Bijective p.h := by
  constructor
  · refine LinearMap.ker_eq_bot.mp (bot_unique ?_)
    intro v hv
    obtain ⟨u,rfl⟩ := P.onto v
    obtain ⟨w,hw⟩ := (Q.exact (p.z u)).mp hv
    obtain ⟨x,rfl⟩ := hp w
    have hz : P.d u.val=0 := u.prop
    obtain ⟨y,_,hy⟩ := hk (u.val-P.d x) (by rw [map_sub,← p.chain,hw];exact sub_self _)
      (by rw [map_sub,hz,P.square,sub_self])
    exact (P.exact u).mpr ⟨y+x,by rw [map_add,hy,sub_add_cancel]⟩
  intro v
  obtain ⟨u,rfl⟩ := Q.onto v
  obtain ⟨x,hx⟩ := hp u.val
  have he : p.f (P.d x)=0 := by rw [← p.chain,hx];exact u.prop
  obtain ⟨y,hy,hd⟩ := hk (P.d x) he (P.square x)
  have hz : P.d (x-y)=0 := by rw [map_sub,hd,sub_self]
  refine ⟨P.cls ⟨x-y,hz⟩,congrArg Q.cls (Subtype.ext ?_)⟩
  change p.f (x-y)=u.val
  rw [map_sub,hx,hy,sub_zero]

theorem compose {P Q R : System} {f : Map P Q} {g : Map Q R}
    (a : Bijective f.h) (b : Bijective g.h) : Bijective (g.comp f).h := by
  have he : ⇑(g.comp f).h=⇑g.h ∘ ⇑f.h := funext fun v => by
    obtain ⟨z,rfl⟩ := P.onto v
    rfl
  rw [he];exact b.comp a

variable {K I} (f : A →ₐ[K] B) (J : Ideal B)
theorem project (hs : Surjective f) (h : FormalSmooth.Acyclic f J) :
    Bijective (morph f (J:=J) le_rfl).h := by
  apply descent
  · intro y
    choose x hx using fun n => FormalSmooth.surjective f hs J n (y n)
    exact ⟨x,funext hx⟩
  intro x hx hd
  have h₁ n : FormalSmooth.project f J n (x n)=0 := congrFun hx n
  have h₂ n : differentiate K (J.comap f) n (x n)=0 := congrFun hd (n+1)
  choose y hy he using fun n => h.positive n _ (h₁ (n+1)) (h₂ (n+1))
  refine ⟨y,funext hy,funext fun n => ?_⟩
  cases n with
  | zero => exact (h.zero _ (h₁ _) (h₂ _)).symm
  | succ n => exact he n
variable {ι : Type} (v : MvPolynomial ι K →ₐ[K] B) [Algebra.FormallySmooth K B]
theorem smooth (hs : Surjective v) : Bijective (read v le_rfl).h :=
  compose (project v _ hs (FormalSmooth.poincare v ⊥ hs).2) decoded
end Formal
end SharpPeriods.AlgebraicBundleUnion


end

/-! ## Relative formal Mayer–Vietoris and invariance under nilpotents -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleUnion
open AlgebraicBundleLine AlgebraicBundleGM DeRham
namespace Formal
variable (K : Type) [CommRing K] [Algebra ℂ K]
    {A B C : Type} [CommRing A] [Algebra ℂ A] [Algebra K A] [IsScalarTower ℂ K A]
    [CommRing B] [Algebra ℂ B] [Algebra K B] [IsScalarTower ℂ K B]
    [CommRing C] [Algebra ℂ C] [Algebra K C] [IsScalarTower ℂ K C]
    (I : Ideal A) {J : Ideal B} {L : Ideal C}

variable {I} {I' X Y : Ideal A}
abbrev along (h : I≤I') := morph (AlgHom.id K A) (J:=I') (I:=I) h
theorem along_eq (h : I≤I') (n : ℕ) (x : (total K I).E) :
    (along K h).f x n=FormalUnion.Completion.project h (x n) := by
  refine Adic.ext fun r => ?_
  have t := Adic.lifts I r (x n)
  exact ⟨_,Thickening.forward (K:=K) (J:=I') h n t,FormalUnion.Completion.lifts_project h t⟩
variable (a : X ≤ I) (b : X ≤ I') (c : I ≤ Y) (d : I' ≤ Y)
theorem square : Map.Commutes (along K a) (along K d) (along K b) (along K c) := by
  intro x
  let v := AlgHom.id K A
  exact (comp v (J:=I) a v (L:=Y) c (a.trans c) x).symm.trans (comp v (J:=I') b v (L:=Y) d (a.trans c) x)

variable [IsNoetherianRing A]
theorem thick (h : I≤I') (he : I'≤I.radical) : Bijective (along K h).h := by
  obtain ⟨q,hq⟩ := Ideal.exists_pow_le_of_le_radical_of_fg he (IsNoetherian.noetherian _)
  have ht n := Thickening.completed (K:=K) hq h n
  apply Map.bijective
  constructor
  · exact fun x y he => funext fun n => (ht n).1 (congrFun he n)
  intro x
  choose y hy using fun n => (ht n).2 (x n)
  exact ⟨y,funext hy⟩

theorem mayer [Algebra.Smooth K A] (hX : X=I⊓I') (hY : Y=I⊔I') :
    Bijective (square K a b c d).mv.h := by
  have (n : ℕ) : Module.Finite A (Omega K A n) := AlgebraicBundleCut.finite _ _ n
  let e (n : ℕ) := FormalUnion.Completion.square (M:=Omega K A n) hX hY a b c d
  apply Cochains.exact_cone
  · rintro ⟨x,y⟩ he
    change (along K c).f x - (along K d).f y = 0 at he
    have hm n : FormalUnion.Completion.project c (x n)=FormalUnion.Completion.project d (y n) := by
      rw [← along_eq K,← along_eq K];exact congrFun (sub_eq_zero.mp he) n
    choose u h₁ h₂ using fun n => (e n).glues _ _ (hm n)
    exact ⟨u,Prod.ext (funext fun n => (along_eq K a n u).trans (h₁ n))
      (funext fun n => (along_eq K b n u).trans (h₂ n))⟩
  · intro z
    choose x y he using fun n => (e n).onto (z n)
    refine ⟨(x,y),funext fun n => ?_⟩
    change (along K c).f x n - (along K d).f y n = z n
    exact (congrArg₂ (·-·) (along_eq K c n x) (along_eq K d n y)).trans (he n)
  intro x y he
  apply sub_eq_zero.mp
  have h₁ : (along K a).f (x-y)=0 := by rw [map_sub,sub_eq_zero];exact congrArg Prod.fst he
  have h₂ : (along K b).f (x-y)=0 := by rw [map_sub,sub_eq_zero];exact congrArg Prod.snd he
  exact funext fun n => (e n).detects _ ((along_eq K a n _).symm.trans (congrFun h₁ n))
    ((along_eq K b n _).symm.trans (congrFun h₂ n))
end Formal
end SharpPeriods.AlgebraicBundleUnion
