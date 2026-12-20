module

public import PeriodSpecializationSheaf.Restriction

@[expose] public section

/-!
# Clearing denominators of sections of a vector bundle on a smooth affine open
-/

namespace SharpPeriods.SpecializationSheaf

open Set Function CategoryTheory AlgebraicGeometry AlgebraicBundle AlgebraicBundleFree.Presented

set_option autoImplicit false

noncomputable section

/-!
## Extending sections after multiplication by powers of a function
-/

section f3clear

open scoped AlgebraicGeometry Classical
variable {X : Schemes.Space} {M : X.left.Modules} (U : Op X) (f : Op.ring U)
  (v : Op.sections (Op.basic U f) M)

def Represents (V : X.left.Opens) (k : V ≤ U.val) (s : Γ(M,V)) (n : ℕ) :=
  ∀ (x : Schemes.Point X) (hx : Schemes.origin x ∈ V) (e : Dual M x),
    e.eval s = value f x (k hx) ^ n * e.eval v

theorem local_clear (V : Op X) (k : V ≤ U) (B : Frame.Basis M V.val) :
    ∃ n : ℕ, ∀ m > n,∃ s,Represents U f v V.val k s m := by
  let r := Op.res U V k f
  let W := Op.basic V r
  have h : W.val = V.val ⊓ (Op.basic U f).val := basic_res k f
  have p : W ≤ Op.basic U f := h.le.trans inf_le_right
  obtain ⟨n,w,_,he⟩ := free V r (v := restrict M p v) B
  refine ⟨n,fun m hm => ⟨r^(m-n) • w,fun x hx e => ?_⟩⟩
  change e.eval (Stalk.cutRing k f ^ (m-n) • w) = _
  rw [evaluate e hx]
  by_cases h0 : value f x (k hx) = 0
  · simp only [h0,zero_pow (Nat.sub_ne_zero_of_lt hm),zero_pow (by omega : m ≠ 0),zero_mul]
  have hy : Schemes.origin x ∈ W.val := by rw [h];exact ⟨hx,(basic_iff _ _ _).mpr h0⟩
  have ht : e.eval w = value f x (k hx)^n * e.eval v := by
    rw [← e.restrict (Op.basic_le V r) hy w]
    change e.eval (take M V r w) = _
    rw [← he]
    change e.eval (Stalk.cutRing (Op.basic_le V r) r ^ n • Stalk.cut M p v) = _
    rw [evaluate e hy,e.restrict p hy v]
    have eq : value r x hx = value f x (k hx) := congrArg (Stalk.char x) (Stalk.scalar_cut _ k hx f)
    rw [eq]
  rw [ht,← mul_assoc,← pow_add,Nat.sub_add_cancel hm.le]

end f3clear

/-!
## Clearing denominators of sections of a vector bundle on a smooth affine open
-/

section f3extend

open scoped AlgebraicGeometry Classical
variable {X : Schemes.Space} {M : X.left.Modules} [Smooth X.hom]
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (U : Op X) (f : Op.ring U)

theorem lifts (v : Op.sections (Op.basic U f) M) : Clears M U f ⊤ v := by
  obtain ⟨t,hk,ht⟩ := cover_compact M _ U.property.isCompact
  let V := fun i : t => i.val.U.val
  have k (i : t) : i.val.U ≤ U := hk _ i.prop
  choose n hn using fun i : t => local_clear U f v i.val.U (k i) i.val.basis
  let m := Finset.univ.sup n+1
  choose s hs using fun i : t => hn i m (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))
  have hc : M.presheaf.IsCompatible V s := by
    intro i j
    change Stalk.cut M (show V i ⊓ V j ≤ V i from inf_le_left) (s i) = Stalk.cut M inf_le_right (s j)
    refine RationalMorphism.separates _ _ fun x hx e => ?_
    rw [e.restrict _ hx,e.restrict _ hx,hs i x hx.1,hs j x hx.2]
  have hh : U.val ≤ ⨆ i,V i := by
    intro x hx
    obtain ⟨i,hi,hv⟩ := ht x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i,hi⟩,hv⟩
  obtain ⟨w,hw,_⟩ := (RationalMorphism.sheaf M).existsUnique_gluing' V U.val (fun i => homOfLE (k i)) hh s hc
  refine ⟨m,w,Submodule.mem_top,RationalMorphism.separates _ _ fun x hx e => ?_⟩
  obtain ⟨i,hi,hv⟩ := ht _ (Op.basic_le U f hx)
  let j : t := ⟨i,hi⟩
  change e.eval (Stalk.cutRing (Op.basic_le U f) f ^ m • v) = e.eval (Stalk.cut M (Op.basic_le U f) w)
  rw [evaluate e hx,e.restrict _ hx,← e.restrict (k j) hv w,show Stalk.cut M (k j) w = s j from hw j,
    hs j x hv]

theorem detect (Q : Submodule (Op.ring U) (Op.sections U M)) {v : Op.sections U M}
    (h : take M U f v ∈ extended U f Q) : ∃ k,f^k • v ∈ Q := by
  obtain ⟨k,w,hw,he⟩ := clears U f Q h
  rw [← map_pow,← scalar] at he
  refine ⟨k+1,?_⟩
  rw [pow_succ',mul_smul,times f he]
  exact Q.smul_mem f hw

theorem local_mem (Q : Submodule (Op.ring U) (Op.sections U M)) (s : Set (Op.ring U)) (h : Ideal.span s = ⊤)
    {v : Op.sections U M} (hv : ∀ f ∈ s,take M U f v ∈ extended U f Q) : v ∈ Q :=
  Q.mem_of_span_eq_top_of_smul_pow_mem s h v fun i => detect _ _ Q (hv _ i.prop)

end f3extend

end
end SharpPeriods.SpecializationSheaf
