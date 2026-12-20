module

public import PeriodAlgebraicBundleCone

@[expose] public section

/-! # Transport of supports through a change of algebra coordinates -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupportChange
open AlgebraicBundleMotion AlgebraicBundleUnion AlgebraicBundleAdic SharpPeriods.Homotopy
variable {K A B : Type} [CommRing K] [Algebra ℂ K] [CommRing A] [Algebra K A] [Algebra ℂ A] [IsScalarTower ℂ K A]
    [CommRing B] [Algebra K B] [Algebra ℂ B] [IsScalarTower ℂ K B]
variable (f : A ≃ₐ[K] B) {I J : Ideal B}
def conjugate (T : Motion K B B) : Motion K A A where
  point t := f.symm.toAlgHom.comp ((T.point t).comp f.toAlgHom)
  varies x := by
    obtain ⟨v,hv⟩ := T.varies (f x)
    exact ⟨_,hv.map ((f.symm.toAlgHom.restrictScalars ℂ).toLinearMap)⟩
def move (T : Contraction K I J) : Contraction K (I.comap f.toAlgHom) (J.comap f.toAlgHom) := by
  have h (t) (U V : Ideal B) (he : U≤V.comap (T.F.point t)) :
      U.comap f.toAlgHom ≤ (V.comap f.toAlgHom).comap ((conjugate f T.F).point t) := by
    intro x hx
    change f (f.symm (T.F.point t (f x)))∈V
    rw [f.apply_symm_apply];exact he hx
  refine ⟨Ideal.comap_mono T.small,conjugate f T.F,fun t=>h t _ _ (T.first t),
    fun t=>h t _ _ (T.second t),?_,h 0 _ _ T.zero⟩
  apply AlgHom.ext;intro x
  change f.symm (T.F.point 1 (f x))=x
  rw [T.identity,AlgHom.id_apply,f.symm_apply_apply]
theorem transfer (h : Supported K I) : Supported K (I.comap f.toAlgHom) := by
  induction h with
  | pieces h => exact .pieces (Pieces.pull _ f.surjective _ h)
  | same h _ a => exact .same (by rw [← Ideal.comap_radical,← Ideal.comap_radical,h]) a
  | union _ _ _ a b c => rw [join f.toAlgHom f.surjective] at c;exact .union a b c
  | shrink T _ a => exact .shrink (move f T) a
include f in
theorem equiv (h : Supported K (⊥:Ideal A)) : Supported K (⊥:Ideal B) := by
  have e := transfer f.symm h
  have he : (⊥:Ideal A).comap f.symm.toAlgHom=⊥ := le_bot_iff.mp fun x hx => f.symm.injective ((show f.symm x=0 from hx).trans (map_zero _).symm)
  rwa [he] at e

end SharpPeriods.AlgebraicBundleSupportChange


end

/-! ## Tensor products of closed supports -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupportChange
open AlgebraicBundleMotion AlgebraicBundleUnion AlgebraicBundleAdic SharpPeriods.Homotopy
variable {K A B : Type} [CommRing K] [Algebra ℂ K] [CommRing A] [Algebra K A] [Algebra ℂ A] [IsScalarTower ℂ K A]
open scoped TensorProduct
variable (L : Type) [CommRing L] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
abbrev map := Algebra.TensorProduct.includeRight (A:=L) (R:=K) (B:=A)
variable (I J : Ideal A)
abbrev ext := I.map (map (K:=K) L)
omit [Algebra ℂ A] [IsScalarTower ℂ K A] [Algebra ℂ K] [Algebra ℂ L] [IsScalarTower ℂ K L] in
theorem rad : (ext (K:=K) L I.radical).radical=(ext (K:=K) L I).radical :=
  le_antisymm (Ideal.radical_le_radical_iff.mpr (Ideal.map_radical_le _))
    (Ideal.radical_mono (Ideal.map_mono Ideal.le_radical))
omit [Algebra ℂ A] [IsScalarTower ℂ K A] [Algebra ℂ K] [Algebra ℂ L] [IsScalarTower ℂ K L] in
theorem inter : (ext (K:=K) L (I⊓J)).radical=(ext (K:=K) L I ⊓ ext (K:=K) L J).radical := by
  refine le_antisymm (Ideal.radical_mono (Ideal.map_inf_le _)) ?_
  rw [Ideal.radical_inf,← Ideal.radical_mul]
  apply Ideal.radical_mono
  change I.map _ * J.map _ ≤ _
  rw [← Ideal.map_mul]
  exact Ideal.map_mono Ideal.mul_le_inf
omit [Algebra ℂ A] [IsScalarTower ℂ K A] [Algebra ℂ K] [Algebra ℂ L] [IsScalarTower ℂ K L] in
theorem parts (h : Pieces K I) : Pieces L (ext (K:=K) L I) := by
  induction h with
  | @leaf J t =>
    have := t
    exact .leaf (Algebra.Smooth.of_equiv (A:=L ⊗[K] (A ⧸ J)) (Algebra.TensorProduct.tensorQuotientEquiv L A L J))
  | @same I J h _ ih => exact .same (by rw [← rad L I,h,rad]) ih
  | @union U V _ _ _ a b c =>
    have e : ext (K:=K) L (U⊔V)=ext L U⊔ext L V := Ideal.map_sup _ _ _
    exact .same (inter L _ _) (.union a b (e ▸ c))

end SharpPeriods.AlgebraicBundleSupportChange


end

/-! ## Scalar extension of a contracting homotopy -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupportChange
open AlgebraicBundleMotion AlgebraicBundleUnion AlgebraicBundleAdic SharpPeriods.Homotopy
variable {K A B : Type} [CommRing K] [Algebra ℂ K] [CommRing A] [Algebra K A] [Algebra ℂ A] [IsScalarTower ℂ K A]
open scoped TensorProduct
variable (L : Type) [CommRing L] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
abbrev ring := L ⊗[K] A
abbrev morph (g : A→ₐ[K]A) := Algebra.TensorProduct.map (AlgHom.id L L) g
def tensor (F : Motion K A A) : Motion L (ring (K:=K) (A:=A) L) (ring (K:=K) (A:=A) L) where
  point t := morph L (F.point t)
  varies x := by
    induction x using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add];exact ⟨_,hu.choose_spec.add hv.choose_spec⟩
    | tmul a b =>
      let g := ((map (K:=K) (A:=A) L).restrictScalars ℂ).toLinearMap
      let u := (LinearMap.mul ℂ (L ⊗[K] A) (a ⊗ₜ[K] 1)).comp g
      have he (t) : morph L (F.point t) (a ⊗ₜ[K] b) = u (F.point t b) := by
        change _ = (a ⊗ₜ[K] 1)*(1 ⊗ₜ[K] F.point t b)
        rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]
        exact Algebra.TensorProduct.map_tmul _ _ _ _
      simp only [he]
      exact ⟨_,(F.varies b).choose_spec.map u⟩

variable {I J : Ideal A}
def extend (T : Contraction K I J) : Contraction L (ext (K:=K) L I) (ext (K:=K) L J) := by
  have tr (t) (U V : Ideal A) (h : U≤V.comap (T.F.point t)) :
      ext (K:=K) L U ≤ (ext L V).comap ((tensor L T.F).point t) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change Algebra.TensorProduct.map _ _ (1 ⊗ₜ[K] x)∈ext L V
    rw [Algebra.TensorProduct.map_tmul]
    exact (Ideal.le_comap_map (f:=map L)) (h hx)
  refine ⟨Ideal.map_mono T.small,tensor L T.F,fun t=>tr t _ _ (T.first t),fun t=>tr t _ _ (T.second t),
    ?_,tr 0 _ _ T.zero⟩
  change morph L (T.F.point 1)=_
  rw [T.identity]
  ext; simp [morph]
theorem support (p : Supported K I) : Supported L (ext (K:=K) L I) := by
  induction p with
  | pieces t => exact .pieces (parts L _ t)
  | @same I J h _ ih => exact .same (by rw [← rad L I,h,rad]) ih
  | @union U V _ _ _ a b c =>
    have e : ext (K:=K) L (U⊔V)=ext L U⊔ext L V := Ideal.map_sup _ _ _
    exact .same (inter L _ _) (.union a b (e ▸ c))
  | shrink h _ ih => exact .shrink (extend L h) ih
theorem whole (p : Supported K (⊥:Ideal A)) : Supported L (⊥:Ideal (L ⊗[K] A)) := by
  have h := support L p
  rwa [ext,Ideal.map_bot] at h

end SharpPeriods.AlgebraicBundleSupportChange


end

/-! ## The support criterion crosses any Cartesian affine square -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupportChange
open AlgebraicBundleMotion AlgebraicBundleUnion AlgebraicBundleAdic SharpPeriods.Homotopy
variable {K A B : Type} [CommRing K] [Algebra ℂ K] [CommRing A] [Algebra K A] [Algebra ℂ A] [IsScalarTower ℂ K A]
open scoped TensorProduct
variable (L : Type) [CommRing L] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
variable [CommRing B] [Algebra ℂ B] [Algebra L B] [IsScalarTower ℂ L B]
    [Algebra K B] [IsScalarTower K L B] [IsScalarTower ℂ K B]
    (f : A →ₐ[K] B)
abbrev multiply := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom L L B) f (fun _ _ => Commute.all _ _)
abbrev right := ((map (K:=K) (A:=A) L).restrictScalars ℂ)
def Universal : Prop :=
  ∀(D : Type) [CommRing D] [Algebra ℂ D] (a : A→ₐ[ℂ]D) (b : L→ₐ[ℂ]D),
    a.comp (IsScalarTower.toAlgHom ℂ K A)=b.comp (IsScalarTower.toAlgHom ℂ K L) →
    ∃! u:B→ₐ[ℂ]D, u.comp (f.restrictScalars ℂ)=a ∧ u.comp (IsScalarTower.toAlgHom ℂ L B)=b
theorem iso (u : Universal L f) : Bijective (multiply L f) := by
  let D := L ⊗[K] A
  let a := right (K:=K) (A:=A) L
  let b := IsScalarTower.toAlgHom ℂ L D
  have ha : a.comp (IsScalarTower.toAlgHom ℂ K A)=b.comp (IsScalarTower.toAlgHom ℂ K L) := by
    apply AlgHom.ext;intro x
    exact ((map L).commutes x).trans (IsScalarTower.algebraMap_apply K L D x)
  obtain ⟨r,⟨hr,hs⟩,_⟩ := u D a b ha
  let g := (multiply L f).restrictScalars ℂ
  have hf (x y) : multiply L f (x ⊗ₜ[K] y)=algebraMap L B x*f y := Algebra.TensorProduct.lift_tmul ..
  have hg : g.comp a=f.restrictScalars ℂ := by
    apply AlgHom.ext;intro x
    change multiply L f (1 ⊗ₜ[K] x)=_
    rw [hf,map_one,one_mul];rfl
  have hb : g.comp b=IsScalarTower.toAlgHom ℂ L B := AlgHom.ext fun x => (multiply L f).commutes x
  have l : LeftInverse r (multiply L f) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul x y =>
      rw [hf,map_mul,show r (algebraMap L B x)=b x from DFunLike.congr_fun hs x,show r (f y)=a y from DFunLike.congr_fun hr y]
      change (x ⊗ₜ[K] 1)*(1 ⊗ₜ[K] y)=_
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  have p : (f.restrictScalars ℂ).comp (IsScalarTower.toAlgHom ℂ K A)=
      (IsScalarTower.toAlgHom ℂ L B).comp (IsScalarTower.toAlgHom ℂ K L) :=
    AlgHom.ext fun x => (f.commutes x).trans (IsScalarTower.algebraMap_apply K L B x)
  have e : g.comp r = AlgHom.id ℂ B := (u B _ _ p).unique
    ⟨by rw [AlgHom.comp_assoc,hr,hg],by rw [AlgHom.comp_assoc,hs,hb]⟩ ⟨rfl,rfl⟩
  exact ⟨l.injective,fun y => ⟨r y,DFunLike.congr_fun e y⟩⟩
theorem closed (u : Universal L f) (p : Supported K (⊥:Ideal A)) : Supported L (⊥:Ideal B) :=
  equiv (AlgEquiv.ofBijective (multiply L f) (iso L f u)) (whole L p)

end SharpPeriods.AlgebraicBundleSupportChange


end

/-! ## A change of base with a prescribed complex structure map -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupportChange

open AlgebraicBundleMotion
variable {K L A B : Type} [CommRing K] [Algebra ℂ K] [CommRing A] [Algebra K A] [Algebra ℂ A]
    [IsScalarTower ℂ K A] [CommRing L] [Algebra ℂ L] [CommRing B] [Algebra L B] [Algebra ℂ B]
    [IsScalarTower ℂ L B] (p : K→ₐ[ℂ]L) (f : A→ₐ[ℂ]B)
abbrev ground (K A : Type) [CommRing K] [Algebra ℂ K] [CommRing A] [Algebra K A] [Algebra ℂ A]
    [IsScalarTower ℂ K A] := IsScalarTower.toAlgHom ℂ K A
structure Pushout : Prop where
  comm : f.comp (ground K A)=(ground L B).comp p
  lift : ∀(D : Type) [CommRing D] [Algebra ℂ D] (a : A→ₐ[ℂ]D) (b : L→ₐ[ℂ]D),
    a.comp (ground K A)=b.comp p → ∃! u:B→ₐ[ℂ]D, u.comp f=a ∧ u.comp (ground L B)=b
theorem push (e : Pushout p f) (h : Supported K (⊥:Ideal A)) : Supported L (⊥:Ideal B) := by
  let _ := p.toRingHom.toAlgebra
  let _ := ((ground L B).comp p).toRingHom.toAlgebra
  have : IsScalarTower ℂ K L := .of_algebraMap_eq fun x => (p.commutes x).symm
  have : IsScalarTower ℂ K B := .of_algebraMap_eq fun x => (((ground L B).comp p).commutes x).symm
  have : IsScalarTower K L B := .of_algebraMap_eq fun _ => rfl
  let g : A→ₐ[K]B := ⟨f.toRingHom,DFunLike.congr_fun e.comm⟩
  exact closed L g e.lift h

def Claims : Prop :=
  ∀{K L A B : Type} [CommRing K] [Algebra ℂ K] [CommRing A] [Algebra K A] [Algebra ℂ A]
    [IsScalarTower ℂ K A] [CommRing L] [Algebra ℂ L] [CommRing B] [Algebra L B] [Algebra ℂ B]
    [IsScalarTower ℂ L B] (p : K→ₐ[ℂ]L) (f : A→ₐ[ℂ]B),
    Pushout p f → Supported K (⊥:Ideal A) → Supported L (⊥:Ideal B)
theorem verified : Claims := @push

end SharpPeriods.AlgebraicBundleSupportChange
