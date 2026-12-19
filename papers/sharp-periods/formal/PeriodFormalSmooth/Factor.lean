module

public import PeriodFormalSmooth.TransferSurj
public import PeriodDeRham
public import PeriodHomotopy.Cartan

@[expose] public section

/-!
# Congruences between symbols

If the entries agree to order r+1, their wedges
of differentials agree to order r.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.DeRham
open scoped Classical

namespace SharpPeriods.FormalSmooth

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (I : Ideal A) {r n : ℕ}

abbrev Level (K : Type) [CommRing K] [Algebra K A] (I : Ideal A) (n r : ℕ) :=
  Omega K A n ⧸ Adic.power I (Omega K A n) r

abbrev drop (K : Type) [CommRing K] [Algebra K A] (I : Ideal A) (n r : ℕ) :=
  (Adic.power I (Omega K A n) r).mkQ

theorem lower_pow {a : A} (h : a ∈ I^(r+1)) : a ∈ I^r := Ideal.pow_le_pow_right (Nat.le_succ r) h

theorem scale_mem {a : A} (h : a ∈ I^r) (u : Omega K A n) : a • u ∈ Adic.power I _ r :=
  Submodule.smul_mem_smul h Submodule.mem_top

theorem kills {a : A} (h : a ∈ I^r) (u : Level K I n r) : a • u = 0 := by
  obtain ⟨x,rfl⟩ := (Adic.power I (Omega K A n) r).mkQ_surjective u
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (scale_mem I h x)

theorem wedge_mem {a : A} (h : a ∈ I^(r+1)) (u : Omega K A n) : wedge K a n u ∈ Adic.power I _ r := by
  have hd := Adic.differential I n r (scale_mem I h u)
  rw [leibniz] at hd
  exact (Submodule.add_mem_iff_right _ (scale_mem I (lower_pow I h) _)).mp hd

theorem wedge_congr {a b : A} {u v : Omega K A n} (h : a-b ∈ I^(r+1)) (hg : u-v ∈ Adic.power I _ r) :
    wedge K a n u - wedge K b n v ∈ Adic.power I _ r := by
  have he : wedge K a n u - wedge K b n v = wedge K (a-b) n u + wedge K b n (u-v) := by
    rw [← sub_add_cancel a b,wedge_add,LinearMap.add_apply,map_sub,add_sub_cancel_right]
    abel
  rw [he]
  exact Submodule.add_mem _ (wedge_mem I h u) (Adic.linear I (wedge K b n) r hg)

theorem symbol_congr {u v : Word A n} (h : ∀ i, u i - v i ∈ I^(r+1)) :
    symbol K u - symbol K v ∈ Adic.power I _ r := by
  induction n with
  | zero => rw [Subsingleton.elim u v,sub_self]; exact Submodule.zero_mem _
  | succ n ih =>
    have h₁ : ∀ i, Fin.tail u i - Fin.tail v i ∈ I^(r+1) := fun i => h i.succ
    have he := wedge_congr I (h 0) (ih h₁)
    rwa [wedge_apply,wedge_apply,Fin.cons_self_tail,Fin.cons_self_tail] at he

end SharpPeriods.FormalSmooth

end

/-!
## Factoring a finite-order pullback through a quotient

The scalar action factors through the quotient
of the coordinate ring. Congruence of symbols
then gives the corresponding action on forms.
-/

noncomputable section

set_option autoImplicit false

open Function SharpPeriods.DeRham
open scoped Classical

namespace SharpPeriods.FormalSmooth

variable {K A B C : Type} [CommRing K] [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C] (f : A →ₐ[K] B) (g : A →ₐ[K] C) (I : Ideal C) (r : ℕ)

structure Factor : Prop where
  onto : Function.Surjective f
  high : RingHom.ker f.toRingHom ≤ (I^(r+1)).comap g

namespace Factor

variable {f g I r} (h : Factor f g I r) (n : ℕ)

def scalar : B →+* Module.End C (Level K I n r) :=
  f.toRingHom.liftOfSurjective h.onto ⟨(Module.toModuleEnd C (Level K I n r)).comp g.toRingHom,by
    intro a ha
    refine LinearMap.ext (fun x => ?_)
    exact kills I (lower_pow I (h.high ha)) x⟩

@[instance_reducible] def moduleOver : Module B (Level K I n r) :=
  Module.compHom (Level K I n r) (h.scalar n)

theorem scale (a : A) (x : Level K I n r) :
    letI := h.moduleOver n
    f a • x = g a • x := by
  change h.scalar n (f a) x = _
  have he : (h.scalar n).comp f.toRingHom = (Module.toModuleEnd C (Level K I n r)).comp g.toRingHom :=
    RingHom.liftOfSurjective_comp _ _ _
  exact DFunLike.congr_fun (DFunLike.congr_fun he a) x

def lift : B → A := Function.surjInv h.onto

theorem lift_eq (b : B) : f (h.lift b) = b := Function.rightInverse_surjInv h.onto b

def read (v : Word B n) : Level K I n r := drop K I n r (symbol K (g ∘ h.lift ∘ v))

theorem read_eq (v : Word A n) : h.read n (f ∘ v) = drop K I n r (symbol K (g ∘ v)) := by
  apply (Submodule.Quotient.eq _).mpr
  refine symbol_congr I fun i => ?_
  change g (h.lift (f (v i))) - g (v i) ∈ I^(r+1)
  rw [← map_sub]
  apply h.high
  change f (h.lift (f (v i)) - v i) = 0
  rw [map_sub,lift_eq,sub_self]

theorem read_update (v : Word B n) (i : Fin n) (b : A) :
    h.read n (update v i (f b)) = drop K I n r (symbol K (update (g ∘ h.lift ∘ v) i (g b))) := by
  have hv : f ∘ h.lift ∘ v = v := funext fun j => h.lift_eq _
  have he := h.read_eq n (update (h.lift ∘ v) i b)
  rwa [map_update,hv,map_update] at he

end Factor
end SharpPeriods.FormalSmooth

end

/-!
## Vanishing of pullbacks of kernel elements

The test is at finite order. It requires no
description of a basis of differential forms.
-/

noncomputable section

set_option autoImplicit false

open Function SharpPeriods.DeRham
open scoped Classical

namespace SharpPeriods.FormalSmooth.Factor

variable {K A B C : Type} [CommRing K] [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C] {f : A →ₐ[K] B} {g : A →ₐ[K] C} {I : Ideal C} {r : ℕ}
    (h : Factor f g I r) (n : ℕ)

theorem rule : letI := h.moduleOver n
    Rule K (h.read n) := by
  let _ := h.moduleOver n
  constructor
  · intro v i j he hi
    unfold read
    rw [symbol_equal K _ (congrArg (g ∘ h.lift) he) hi,map_zero]
  · intro v i a he
    have hv : v = update v i (f (algebraMap K A a)) := by rw [f.commutes,← he,update_eq_self]
    rw [hv,read_update,g.commutes,symbol_base K _ i a (update_self ..),map_zero]
  · intro v i a b
    obtain ⟨p,rfl⟩ := h.onto a
    obtain ⟨q,rfl⟩ := h.onto b
    rw [← map_add,read_update,read_update,read_update,map_add,symbol_sum,map_add]
  · intro v i a b
    obtain ⟨p,rfl⟩ := h.onto a
    obtain ⟨q,rfl⟩ := h.onto b
    rw [← map_mul,read_update,read_update,read_update,map_mul,symbol_mul,map_add,map_smul,map_smul,h.scale,h.scale]

def descend : Omega K B n →+ Level K I n r :=
  letI := h.moduleOver n
  (h.rule n).descend.toAddMonoidHom

theorem term (v : Word A n) (a : A) :
    h.descend n (f a • symbol K (f ∘ v)) = drop K I n r (g a • symbol K (g ∘ v)) := by
  let _ := h.moduleOver n
  change (h.rule n).descend (f a • symbol K (f ∘ v)) = _
  rw [map_smul,Rule.on_symbol,h.scale,read_eq,map_smul]

theorem factor (u : Omega K A n) :
    h.descend n (pull f n u) = drop K I n r (pull g n u) := by
  induction u using Homotopy.induction with
  | h a v => rw [pull_smul,pull_smul,pull_symbol,pull_symbol,term]
  | hadd x y hx hy => simp only [map_add,hx,hy]

variable {n} {J : Ideal B} (he : J.comap f ≤ I.comap g)

include h he in
theorem vanishes {x : Omega K A n} (hx : pull f n x ∈ Adic.power J _ r) :
    pull g n x ∈ Adic.power I _ r := by
  obtain ⟨u,hu,hk⟩ := powers f h.onto J n r _ hx
  have hg := Adic.morphism he n r hu
  apply (Submodule.Quotient.mk_eq_zero _).mp
  exact (h.factor n x).symm.trans ((congrArg (h.descend n) hk.symm).trans
    ((h.factor n u).trans ((Submodule.Quotient.mk_eq_zero _).mpr hg)))

include h in
theorem completed {x : Completed K (J.comap f) n} (hx : transfer f (J := J) le_rfl n x = 0) :
    Adic.Vanishes I r (transfer g he n x) := by
  have hu := Adic.lifts _ r x
  have hv := pull_lift f (J := J) le_rfl hu
  rw [hx] at hv
  exact (pull_lift g he hu).vanishes (h.vanishes he hv.null)

end SharpPeriods.FormalSmooth.Factor