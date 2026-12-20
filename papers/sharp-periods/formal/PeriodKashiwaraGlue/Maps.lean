module

public import PeriodKashiwaraGlue.Unique

@[expose] public section

/-!
# Naturality of the canonical weights for morphisms of gluing data
-/

noncomputable section

namespace SharpPeriods.KashiwaraGlue

open Set Function Module
open scoped Classical
set_option autoImplicit false

variable {R V E : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup E] [Module R E]



variable {f : V →ₗ[R] E} {g : E →ₗ[R] V} {W : Flag R V} {P : Flag R E}
  {S X Y : Type} [CommRing S] [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]
  {f' : X →ₗ[S] Y} {g' : Y →ₗ[S] X} {A : Flag S X} {B : Flag S Y}

theorem maps (a : V →+ X) (b : E →+ Y)
    (u : ∀ x,b (f x)=f' (a x)) (v : ∀ y,a (g y)=g' (b y))
    (w : ∀ k,MapsTo a (W k) (A k)) (p : ∀ k,MapsTo b (P k) (B k)) (k : ℤ) :
    MapsTo b (glue f g W P k) (glue f' g' A B k) := by
  intro z t
  obtain ⟨_,⟨x,hx,rfl⟩,y,hy,rfl⟩ := Submodule.mem_sup.mp t
  rw [map_add,u]
  exact Submodule.add_mem _ (Data.image _ (w _ hx))
    (Data.central _ (p _ hy.1) (by rw [← v];exact w _ hy.2))

def shift (W : Flag R V) (a : ℤ) : Flag R V := fun k => W (k-a)

theorem Bounded.shift {W : Flag R V} (h : Bounded W) (a : ℤ) : Bounded (shift W a) := by
  obtain ⟨c,u⟩ := h.first
  obtain ⟨d,w⟩ := h.last
  exact ⟨fun _ _ p => h.mono (sub_le_sub_right p a),⟨c+a,by simpa [KashiwaraGlue.shift]⟩,
    ⟨d+a,by simpa [KashiwaraGlue.shift]⟩⟩

theorem Relative.shift {W M : Flag R V} {N : End R V} (h : Relative N W M) (a : ℤ) :
    Relative N (shift W a) (shift M a) := by
  have q (i j : ℤ) : i-j-a=i-a-j := by omega
  have t (i j : ℤ) : i+j-a=i-a+j := by omega
  refine ⟨h.weights.shift a,h.relative.shift a,fun i => h.stable _,?_,?_,?_⟩
  · intro i
    unfold KashiwaraGlue.shift
    rw [q]
    exact h.move (i-a)
  · intro i j
    unfold KashiwaraGlue.shift
    rw [q (i-j) 1,q (i+j) 1,q i j,q i 1,t i j]
    exact h.injective (i-a) j
  intro i j
  unfold KashiwaraGlue.shift
  rw [q (i-j) 1,q i j,q i 1,t i j]
  exact h.surjective (i-a) j


end SharpPeriods.KashiwaraGlue
