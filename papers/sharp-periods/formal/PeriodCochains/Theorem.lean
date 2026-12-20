module

public import PeriodCochains.Homotopy
public import PeriodCochains.Product

@[expose] public section

/-!
# Comparison, naturality and excision for tame cochains
-/

namespace SharpPeriods.Cochains

open Set Function SharpLN.LN Cycles Cycles.Chains AlgebraicBundleLine

set_option autoImplicit false

noncomputable section

/-!
## Pullback along maps defined only on the specified subspaces
-/

section hLocal

open Triangulating
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m l : ℕ} {U : Set X} {V : Set Y}

def send (g : C(↥U,↥V)) (σ : Simp X n) (h : σ ∈ within U n) : Simp Y n :=
  (incl V).comp (g.comp (internal U ⟨σ,h⟩))

theorem sent (g : C(↥U,↥V)) {σ : Simp X n} (h : σ ∈ within U n) : send g σ h ∈ within V n :=
  fun x => (g ⟨σ x,h x⟩).prop

def Admits (f : C(X,RealSpace m)) (e : C(Y,RealSpace l)) (g : C(↥U,↥V)) : Prop :=
  ∀ k (σ : (active f U).pick k), send g σ.val σ.prop.1 ∈ tame e k

def localPull {f : C(X,RealSpace m)} {e : C(Y,RealSpace l)} (g : C(↥U,↥V)) (h : Admits f e g) :
    Map (active e V).total (active f U).total where
  f := { toFun := fun v k σ => v k ⟨send g σ.val σ.prop.1,sent g σ.prop.1,h k σ⟩
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl }
  chain v := by funext k σ; cases k <;> rfl

def localAll (g : C(↥U,↥V)) : Map (ordinary V).total (ordinary U).total where
  f := { toFun := fun v k σ => v k ⟨send g σ.val σ.prop,sent g σ.prop⟩
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl }
  chain v := by funext k σ; cases k <;> rfl

theorem same_coordinates (f : C(X,RealSpace m)) (e : C(Y,RealSpace m)) (g : C(↥U,↥V))
    (h : ∀ x, e (g x).val = f x.val) : Admits f e g := by
  intro k σ
  have he : e.comp (send g σ.val σ.prop.1) = f.comp σ.val := ContinuousMap.ext fun x => h _
  simpa only [tame,mem_ofPred_eq,he] using σ.prop.2

variable {F : Frame X m} {G : Frame Y l} (a : Captures F U) (b : Captures G V)

theorem local_natural (g : C(↥U,↥V)) (h : Admits F.map G.map g) :
    induced a b g = (localPull g h).h := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := b.bijective.2 x
  have he : (localPull g h).h ((comparison G.map V).h y) = (comparison F.map U).h ((localAll g).h y) := by
    obtain ⟨v,rfl⟩ := (ordinary V).total.onto y
    rfl
  apply (identify a).injective
  rw [induces,identify_eq,he,identify_eq]
  obtain ⟨v,rfl⟩ := (ordinary V).total.onto y
  rfl

include a b in
theorem local_bijective (e : ContinuousMap.HomotopyEquiv U V) (h : Admits F.map G.map e.toFun) :
    Bijective (localPull e.toFun h).h := by
  rw [← local_natural a b _ h]
  exact induced_bijective a b e

end hLocal

/-!
## Comparison, naturality and excision for tame cochains
-/

section hClaims

open Triangulating

def Claims : Prop :=
  (∀ {X : Type} [TopologicalSpace X] {m : ℕ} (F : Frame X m) {D U : Set X},
    Describes F D → IsOpen U → Bijective (comparison F.map (D ∩ U)).h) ∧
  (∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ}
    {F : Frame X m} {G : Frame Y n} {U : Set X} {V : Set Y} (a : Captures F U) (b : Captures G V)
    (e : ContinuousMap.HomotopyEquiv U V), Bijective (induced a b e.toFun) ∧
      ∀ h : Admits F.map G.map e.toFun, induced a b e.toFun = (localPull e.toFun h).h) ∧
  (∀ {X : Type} [TopologicalSpace X] {m : ℕ} (f : C(X,RealSpace m)) {I S T U : Set X}
    (i : I ⊆ S) (j : I ⊆ T) (p : S ⊆ U) (q : T ⊆ U),
    S ∩ T ⊆ I → U ⊆ S ∪ T → IsOpen (incl U ⁻¹' S) → IsOpen (incl U ⁻¹' T) →
    Bijective (mayer f i j p q).h) ∧
  (∀ {X ι : Type} [TopologicalSpace X] {m : ℕ} (f : C(X,RealSpace m)) {V : ι → Set X} {U : Set X}
    (h : ∀ i, V i ⊆ U), (∀ i, IsOpen (incl U ⁻¹' V i)) → U ⊆ ⋃ i, V i →
    Pairwise (fun i j => Disjoint (V i) (V j)) → Bijective (gather f h).f)

theorem verified : Claims := by
  refine ⟨?_,?_,@mayer_bijective,@gather_bijective⟩
  · intro X _ m F D U h hu
    exact (h.relative hu).bijective
  · intro X Y _ _ m n F G U V a b e
    exact ⟨induced_bijective a b e,local_natural a b e.toFun⟩

end hClaims

end
end SharpPeriods.Cochains
