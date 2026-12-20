module

public import PeriodRelativeBettiScalar
public import PeriodRelativeBettiLocal.Sheaf

@[expose] public section

/-!
# Flat fields with rational values on integral cycles
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LocalSystem

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical Topology

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)
variable (U : Opens S)

abbrev values (x : S) := (Scalar.embedding (F.pair x) k).range
abbrev flat := (F.rule k).sections U

def sections : Submodule ℚ (flat F k U) where
  carrier := {s | ∀ x ∈ U, s.val x ∈ values F k x}
  zero_mem' := fun x _ => (values F k x).zero_mem
  add_mem' hs ht := fun x hx => (values F k x).add_mem (hs x hx) (ht x hx)
  smul_mem' c _ hs := fun x hx => (values F k x).smul_mem c (hs x hx)

theorem lattice_iff (hf : F.IntegralFinite k) (s : flat F k U) :
    s ∈ sections F k U ↔ ∀ x ∈ U, s.val x ∈ Submodule.span ℚ (lattice (F.pair x) k) := by
  have he (x : S) : Submodule.span ℚ (lattice (F.pair x) k) = values F k x := by
    let _ := hf x
    exact Scalar.rational_span _ _
  simp only [he]
  rfl

variable {U}

def value {x : S} (hx : x ∈ U) : sections F k U →ₗ[ℚ] values F k x where
  toFun s := ⟨s.val.val x,s.2 x hx⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def res {W : Opens S} (h : W ≤ U) : sections F k U →ₗ[ℚ] sections F k W :=
  ((F.rule k).res h).toAddMonoidHom.toRatLinearMap.restrict fun s hs x hx => by
    change ((F.rule k).res h s).val x ∈ _
    rw [(F.rule k).res_eq h s hx]
    exact hs x (h hx)

theorem res_value {W : Opens S} (h : W ≤ U) {x : S} (hx : x ∈ W) (s : sections F k U) :
    value F k hx (res F k h s) = value F k (h hx) s :=
  Subtype.ext ((F.rule k).res_eq h s.val hx)

def fields : TopCat.Presheaf (ModuleCat.{0} ℚ) (TopCat.of S) where
  obj W := ModuleCat.of ℚ (sections F k W.unop)
  map f := ModuleCat.ofHom (res F k (leOfHom f.unop))
  map_id U := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun (s : sections F k U.unop) => Subtype.ext ?_
    exact ConcreteCategory.congr_hom ((F.rule k).presheaf.map_id U) s.val
  map_comp {U W B} f g := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun (s : sections F k U.unop) => Subtype.ext ?_
    exact ConcreteCategory.congr_hom ((F.rule k).presheaf.map_comp f g) s.val

theorem isSheaf : (fields F k).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι U s h
  let t : ∀ i, sections F k (U i) := s
  let v : ∀ i, flat F k (U i) := fun i => (t i).val
  have hc := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mp (F.rule k).isSheaf
  obtain ⟨a,ha,uniq⟩ := hc U v (fun i j => congrArg Subtype.val (h i j))
  let b : flat F k (iSup U) := a
  have hb (i : ι) : (F.rule k).res (le_iSup U i) b = v i := ha i
  have hj : b ∈ sections F k (iSup U) := by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    rw [← (F.rule k).res_eq (le_iSup U i) b hi,hb]
    exact (t i).2 x hi
  exact ⟨⟨b,hj⟩,fun i => Subtype.ext (hb i),fun d hd => Subtype.ext
    (uniq d.val (fun i => congrArg Subtype.val (hd i)))⟩

def localSystem : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of S) := ⟨fields F k,isSheaf F k⟩

end SharpPeriods.RelativeBetti.LocalSystem
