module

public import PeriodDeligneRelativeCup
public import PeriodPathHomology

@[expose] public section

/-! # The relative endpoint homomorphism -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneEndpoints
open CategoryTheory PathHomology RelativeBetti
open Cycles.Transport (pair)
open DeligneRelativeCup (V strip)
open DelignePairWeights (forget)
open PathCocycles (Arc)
variable {X Y:TopCat.{0}} (U:Set X)

abbrev diff (g:X→ℂ) (p:Arc X) := g (p 1)-g (p 0)
def Constant (g:X→ℂ) := ∀p:Arc U,g (p 1).val=g (p 0).val
theorem cocycle (g:X→ℂ) (h:Constant U g) : PathHomology.Cocycle (pair U) (diff g) :=
  ⟨PathCocycles.Primitive.closed (v:=g) fun _ => rfl,fun p => sub_eq_zero.mpr (h p)⟩
def class_ (g:X→ℂ) (h:Constant U g) : V U 1 := period (pair U) ℂ (cocycle U g h)
theorem killed (g:X→ℂ) (h:Constant U g) (a:ℂ) (r:∀x∈U,g x=a) : class_ U g h=0 := by
  apply exact_zero _ _ _ (fun x => g x-a)
  · intro p;change g _-g _=(g _-a)-(g _-a);abel
  rintro _ ⟨x,rfl⟩
  exact sub_eq_zero.mpr (r x.val x.prop)
theorem constant [DiscreteTopology U] (g:X→ℂ) : Constant U g :=
  fun p => congrArg (fun x:U => g x.val) (PreconnectedSpace.constant inferInstance p.continuous)

variable {U} {T:Set Y} (f:pair T⟶pair U) (g:X→ℂ) (h:Constant U g)
include h in
theorem pulls : Constant T (g ∘ Cycles.Chains.underlying f) := by
  intro p
  have k := ((cocycle U g h).pull f).relative p
  exact sub_eq_zero.mp k
theorem natural : RelativeBetti.pull 1 f (class_ U g h)=
    class_ T (g ∘ Cycles.Chains.underlying f) (pulls f g h) :=
  PathHomology.restriction f (cocycle U g h)
theorem mem : class_ U g h∈(strip U 1).ker := by
  change RelativeBetti.pull 1 (forget U) _=0
  rw [natural]
  exact killed _ _ _ 0 (fun _ u => u.elim)

theorem equal {g':X→ℂ} (h':Constant U g') (a:ℂ) (e:∀x∈U,g x-g' x=a) :
    class_ U g h=class_ U g' h' := by
  have w : Constant U (g-g') := fun p => congrArg₂ (·-·) (h p) (h' p)
  have u := killed U _ w a e
  let S := pair U
  have t : integrate S ℂ (diff (g-g'))=integrate S ℂ (diff g)-integrate S ℂ (diff g') := by
    apply PathHomology.ext
    intro p
    erw [LinearMap.sub_apply,arc_eq _ _ _ (cocycle U _ w).relative,
      arc_eq _ _ _ (cocycle U _ h).relative,arc_eq _ _ _ (cocycle U _ h').relative]
    change (g _-g' _)-(g _-g' _)=(g _-g _)-(g' _-g' _)
    abel
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := PathHomology.onto S ℂ z
  apply sub_eq_zero.mp
  have v : class_ U _ w (cls S ℂ x)=0 := u ▸ rfl
  unfold class_ at v ⊢
  erw [PathHomology.evaluate,t,LinearMap.sub_apply] at v
  erw [PathHomology.evaluate,PathHomology.evaluate]
  exact v

end SharpPeriods.DeligneEndpoints


end

/-! ## Every class vanishing absolutely comes from endpoint differences -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneEndpoints
open CategoryTheory PathHomology RelativeBetti
open Cycles.Transport (pair)
open DeligneRelativeCup (V strip)
open DelignePairWeights (forget)
open PathCocycles (Arc)
variable {X Y:TopCat.{0}} (U:Set X)

abbrev K := (strip U 1).ker
theorem representative (v:K U) : ∃(g:X→ℂ) (h:Constant U g),class_ U g h=v.val := by
  let T := pair U
  let S := pair (∅:Set X)
  let f := forget U
  obtain ⟨r,hr⟩ := (v.val.comp (cls T ℂ)).exists_extend
  let u := r.comp ((chains ℂ f).f 1).hom
  have a : (D S ℂ 0).ker≤u.ker := by
    intro x hx
    let y : PathHomology.Cycles S ℂ := ⟨x,(closed S ℂ).ge hx⟩
    let m := (HomologicalComplex.shortComplexFunctor _ _ 1).map (chains ℂ f)
    let z : PathHomology.Cycles T ℂ := Kronecker.mapped m y
    have c : u x=v.val (cls T ℂ z) := LinearMap.congr_fun hr z
    have b : push ℂ f (cls S ℂ y)=cls T ℂ z := Kronecker.class_map m y
    change u x=0
    rw [c,←b]
    exact LinearMap.congr_fun v.prop (cls S ℂ y)
  obtain ⟨q,hq⟩ := Cochains.factor _ _ a
  let g := fun x:X => q (vertex S ℂ x)
  have p (x:Arc X) : r (arc T ℂ x)=diff g x := by
    have t : u (arc S ℂ x)=r (arc T ℂ x) := congrArg r (map_arc ℂ f x)
    erw [←t,←hq,LinearMap.comp_apply,border,map_sub]
    rfl
  have h : Constant U g := by
    intro x
    apply sub_eq_zero.mp
    change diff g (T.hom.hom.comp x)=0
    erw [←p,arc_zero,map_zero]
  refine ⟨g,h,?_⟩
  have w : integrate T ℂ (diff g)=r := PathHomology.ext T ℂ fun x =>
    (arc_eq T ℂ _ (cocycle U _ h).relative x).trans (p x).symm
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := PathHomology.onto T ℂ z
  exact (PathHomology.evaluate _ _ _ x).trans ((LinearMap.congr_fun w x.val).trans (LinearMap.congr_fun hr x))

end SharpPeriods.DeligneEndpoints


end

/-! ## The canonical integral difference coordinates -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneEndpoints
open CategoryTheory PathHomology RelativeBetti
open Cycles.Transport (pair)
open DeligneRelativeCup (V strip)
open DelignePairWeights (forget)
open PathCocycles (Arc)
variable {X Y:TopCat.{0}} (U:Set X)

def Connected := ∀x y:U,Joined x.val y.val
variable (h:Connected U)
def route (x y:U) := (h x y).some
theorem returns (x y:U) : Returns (pair U) (route U h x y).toContinuousMap :=
  Or.inr ⟨⟨x,(route U h x y).source.symm⟩,⟨y,(route U h x y).target.symm⟩⟩
def read : K U →ₗ[ℂ] (U×U→ℂ) :=
  LinearMap.pi (fun u:U×U => (LinearMap.applyₗ (path (pair U) ℂ _ (returns U h u.1 u.2))).comp (K U).subtype)

theorem computes (v:K U) {g:X→ℂ} (e:Constant U g) (t:class_ U g e=v.val) (x y:U) :
    read U h v (x,y)=g y.val-g x.val := by
  change v.val (path (pair U) ℂ _ (returns U h x y))=_
  erw [←t,class_,PathHomology.value]
  exact congrArg₂ (fun z t => g z-g t) (route U h x y).target (route U h x y).source
theorem integral (v:K U) (t:v.val∈lattice (pair U) 1) (x:U×U) : read U h v x∈RationalHodge.ZC := by
  change v.val (path (pair U) ℂ _ (returns U h x.1 x.2))∈_
  erw [←integer]
  exact t _
theorem injective : Injective (read U h) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro v hv
  obtain ⟨g,e,t⟩ := representative U v
  change read U h v=0 at hv
  change v=0
  apply Subtype.ext
  rw [←t]
  rcases isEmpty_or_nonempty U with b|m
  · exact killed U g e 0 (fun y hy => isEmptyElim (⟨y,hy⟩:U))
  obtain ⟨x⟩ := m
  apply killed U g e (g x.val)
  intro y hy
  apply sub_eq_zero.mp
  exact (computes U h v e t x ⟨y,hy⟩).symm.trans (congrFun hv _)

structure Claims : Prop where
  classes : ∀{X:TopCat.{0}} (U:Set X) (v:V U 1),
    v∈K U ↔ ∃(g:X→ℂ) (e:Constant U g),class_ U g e=v
  marks : ∀{X:TopCat.{0}} (U:Set X) (h:Connected U),Injective (read U h) ∧
    ∀v:K U,v.val∈lattice (pair U) 1 → ∀x,read U h v x∈RationalHodge.ZC
theorem verified : Claims where
  classes U v := ⟨fun a => representative U ⟨v,a⟩,by rintro ⟨g,e,rfl⟩;exact mem g e⟩
  marks U h := ⟨injective U h,integral U h⟩

end SharpPeriods.DeligneEndpoints
