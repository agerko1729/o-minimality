module

public import PeriodTransverseSpecialization.Expansion

@[expose] public section

/-!
# Full transverse graph module and all induced Hodge orders
-/

namespace SharpPeriods.TransverseSpecialization

open Set Function SpecializationRelative SpecializationPiece

set_option autoImplicit false

noncomputable section

/-!
## The normal derivative expansion and its induced order filtration
-/

section t9ordered

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
  {F : FormalConnection.Flat R M} {g : R} (A : KM F g) (h : A.V 1 = ⊤)
variable (d : Derivation ℂ R R) {c : R} (he : d g = 1+c*g)
variable (P : ℤ → Submodule R M) (hp : Antitone P)
  (hd : ∀p,MapsTo (F.apply d) (P (p+1)) (P p))
include hp hd he
theorem normal_raw (j : ℕ) (p : ℤ) (v : supported A) (hv : v∈steps A h P (p+j)) :
    normal A d j v ∈ rawRows A h P p := by
  induction j generalizing p with
  | zero =>
    obtain ⟨w,hw,rfl⟩ := hv
    exact in_raw A h P p 0 hw
  | succ j ih =>
    rw [normal_next]
    apply lowers_raw A h d he P hp hd
    apply ih (p+1)
    rwa [show p+1+↑j=p+↑(j+1) by omega]

theorem raw_normal (j : ℕ) (p : ℤ) (v : M) (hv : v∈P (p+j)) :
    raw A h j v ∈ normalRows A h d P p := by
  induction j generalizing p v with
  | zero => exact in_normal A h d P p 0 (sectionMap A h v) ⟨v,hv,rfl⟩
  | succ j ih =>
    rw [show raw A h (j+1) v = raw A h j (leadingTerm (F := F) d c j v) -
      (connection A 1).apply d (raw A h j v) by rw [difference A h d he,sub_sub_cancel]]
    apply (normalRows A h d P p).sub_mem
    · exact ih p _ (lowers_leading d P hp hd _ j v (by rwa [show p+↑j+1=p+↑(j+1) by omega]))
    apply lowers_normal A h d P p
    apply ih (p+1)
    rwa [show p+1+↑j=p+↑(j+1) by omega]

theorem rows_equal (p : ℤ) : normalRows A h d P p = rawRows A h P p := by
  refine le_antisymm ?_ (generate (project A h).toAddMonoidHom P p _ (fun j v => raw_normal A h d he P hp hd j p v))
  rintro _ ⟨v,hv,rfl⟩
  rw [expansion,Finsupp.liftAddHom_apply,Finsupp.sum]
  exact (rawRows A h P p).sum_mem (fun j _ => normal_raw A h d he P hp hd j p (v j) (hv j))

omit hp hd he in
theorem prescribed (p : ℤ) (w : Piece A 1) :
    w∈rawRows A h P p ↔ w∈induced A 1 (columns P p) := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact marked A 1 (h.ge Submodule.mem_top) hv
  intro hv
  obtain ⟨v,hv',_,e⟩ := SpecializationPiece.lift A 1 hv
  exact ⟨v,hv',e⟩

theorem order (p : ℤ) (w : Jet (supported A)) :
    expansion A d w ∈ induced A 1 (columns P p) ↔ ∀j : ℕ,w j∈steps A h P (p+j) := by
  rw [← prescribed A h,←rows_equal A h d he P hp hd]
  exact ⟨fun ⟨_v,hv,h'⟩ => independent A d he h' ▸ hv, fun h => ⟨w,h,rfl⟩⟩

omit hp hd in
include h in
theorem normal_form : Bijective (expansion A d) := by
  refine ⟨independent A d he,fun v => ?_⟩
  let Q := fun _ : ℤ => (⊤ : Submodule R M)
  have hv : v∈normalRows A h d Q 0 := by
    rw [rows_equal A h d he Q (fun _ _ _ => le_rfl) (fun _ _ _ => Submodule.mem_top)]
    obtain ⟨w,_,hw⟩ := SpecializationPiece.surjective A 1 v
    exact ⟨w,fun _ => Submodule.mem_top,hw⟩
  obtain ⟨u,_,hu⟩ := hv
  exact ⟨u,hu⟩

end t9ordered

/-!
## Weight and Hodge tests on every normal coefficient
-/

section t9whole

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
  {F : FormalConnection.Flat R M} {g : R} (A : KM F g) (h : A.V 1 = ⊤)
variable (d : Derivation ℂ R R) {c : R} (he : d g = 1+c*g)
variable (P : ℤ → Submodule R M) (hp : Antitone P)
  (hd : ∀p,MapsTo (F.apply d) (P (p+1)) (P p))
variable [Module.Finite R M] [Algebra.Smooth ℂ R]
include h hp hd he in
theorem order_full (hs : ∀p,Saturated g (P p)) (p : ℤ) (w : Jet (supported A)) :
    expansion A d w ∈ induced A 1 (columns P p) ↔
      ∀j : ℕ,(w j).val ∈ induced A 1 (columns P (p+j)) := by
  rw [order A h d he P hp hd]
  refine forall_congr' fun (j : ℕ) => ?_
  let K := fun n : ℕ => P (p+j+n)
  have hk : Antitone K := fun n m h => hp (by omega)
  have hh := filtered A h K hk (fun n => hs _)
  have he' : K 0 = P (p+j) := by simp [K]
  rw [he'] at hh
  change w j ∈ (P _).map _ ↔ _
  rw [hh]
  rfl

end t9whole

/-!
## Full transverse graph module and all induced Hodge orders
-/

section t9marked

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
  (f : X ⟶ Y) (U : Op X) (V : Op Y) (h : U.val ≤ f.left ⁻¹ᵁ V.val)
open HodgeComparison HodgeBundles GeometricPeriods
variable {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f)
  (D : Image P) (E : Image Q) {k : AlgebraicBundleInverse.Inverse f D.M ≅ E.M}
  (hk : AlgebraicBundleInverse.Agrees f C D E k)
variable {g : Op.ring V} (T : Divisor (ring f U V h) g) (A : KM (D.F.affine V) g)
open SpecializationMonodromy
variable {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth)
  (d : Derivation ℂ (Op.ring V) (Op.ring V)) {c : Op.ring V} (he : d g=1+c*g)

def Direct :=
  Bijective (expansion A d) ∧
  (∀ (w : Jet (supported A)) i, expansion A d w ∈ W B A 1 i ↔ ∀j,(w j).val ∈ W B A 1 i) ∧
  (∀ (w : Jet (supported A)) p, expansion A d w ∈ H B A 1 p ↔ ∀j : ℕ,(w j).val ∈ H B A 1 (p+j))

include he in
theorem direct : Direct V D A B d := by
  have _ := SpecializationSheaf.finite D.M V
  have h := top A ⟨d,c,he⟩
  refine ⟨normal_form A h d he,fun w i => ?_,fun w p => ?_⟩
  · let K := fun _ : ℤ => (B.W i).sections V
    have hb (p : ℤ) : MapsTo ((D.F.affine V).apply d) (K (p+1)) (K p) := by
      rintro _ ⟨s,rfl⟩
      exact B.stable i V d s
    exact order_full A h d he K (fun _ _ _ => le_rfl) hb (fun _ => SpecializationSheaf.saturated _ _ _) 0 w
  let K := fun p : ℤ => (B.G (p+1)).sections V
  have hb (p : ℤ) : MapsTo ((D.F.affine V).apply d) (K (p+1)) (K p) := by
    rintro _ ⟨s,rfl⟩
    exact B.griffiths (p+1) V d s
  exact order_full A h d he K (fun p q h => SpecializationFlags.down B V (by omega)) hb
    (fun _ => SpecializationSheaf.saturated _ _ _) p w

end t9marked

end
end SharpPeriods.TransverseSpecialization
