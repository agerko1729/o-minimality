module

public import PeriodTransverseSpecialization.Geometric

@[expose] public section

/-!
# The graph and the normal direction generate the same filtered pieces
-/

namespace SharpPeriods.TransverseSpecialization

open Set Function SpecializationRelative SpecializationPiece

set_option autoImplicit false

noncomputable section

/-!
## The supported direct image in a choice of normal direction
-/

section t9normalpow

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
  {F : FormalConnection.Flat R M} {g : R} (A : KM F g) (h : A.V 1 = ⊤)
variable (d : Derivation ℂ R R) {c : R} (he : d g = 1+c*g)

def normal : ℕ → supported A →+ Piece A 1
  | 0 => (supported A).subtype.toAddMonoidHom
  | n+1 => ((connection A 1).apply d).comp (normal n)

theorem normal_next (n : ℕ) (w : supported A) :
    normal A d (n+1) w = (connection A 1).apply d (normal A d n w) := rfl

def expansion : Jet (supported A) →+ Piece A 1 := Finsupp.liftAddHom (normal A d)
theorem expand (n : ℕ) (w : supported A) :
    expansion A d (Finsupp.single n w) = normal A d n w := Finsupp.liftAddHom_apply_single ..

include he
theorem leading (n : ℕ) (w : supported A) :
    g^(n+1) • normal A d n w = 0 ∧ (g^n • normal A d n w = 0 → w=0) := by
  induction n with
  | zero =>
    rw [pow_one,pow_zero,one_smul]
    exact ⟨w.prop,fun h => Subtype.ext h⟩
  | succ n ih =>
    let v := normal A d n w
    have hd : d (g^(n+1)) = (↑(n+1):R)*g^n + (↑(n+1):R)*c*g^(n+1) := by
      rw [d.leibniz_pow,Nat.add_sub_cancel,he,nsmul_eq_mul,smul_eq_mul,pow_succ]
      ring
    have hu : g^(n+1) • normal A d (n+1) w = - ((↑(n+1):R) • g^n • v) := by
      have hr := (connection A 1).leibniz d (g^(n+1)) v
      rw [ih.1,map_zero,hd,add_smul,mul_smul,mul_smul,ih.1,smul_zero,add_zero] at hr
      exact eq_neg_of_add_eq_zero_right hr.symm
    constructor
    · rw [pow_succ',mul_smul,hu,smul_neg,smul_comm,← mul_smul g,← pow_succ',ih.1,smul_zero,neg_zero]
    intro hz
    rw [hu,neg_eq_zero] at hz
    apply ih.2
    rw [← one_smul R (g^n • v),← inverse (R := R) n,mul_comm,mul_smul,hz,smul_zero]

theorem kills_lower {j n : ℕ} (hj : j<n) (w : supported A) : g^n • normal A d j w = 0 := by
  rw [←Nat.sub_add_cancel hj,pow_add,mul_smul,(leading A d he j w).1,smul_zero]

theorem independent_zero (w : Jet (supported A)) (hw : expansion A d w=0) : w=0 := by
  classical
  by_contra hn
  have hs := (Finsupp.support_nonempty_iff (f := w)).mpr hn
  let j := w.support.max' hs
  have hj := Finset.max'_mem w.support hs
  have hz := congrArg (g^j • ·) hw
  rw [expansion,Finsupp.liftAddHom_apply,Finsupp.sum,Finset.smul_sum,smul_zero,
    Finset.sum_eq_single_of_mem j hj (fun i hi hij => kills_lower A d he
      (lt_of_le_of_ne (Finset.le_max' _ _ hi) hij) _)] at hz
  exact Finsupp.mem_support_iff.mp hj ((leading A d he j (w j)).2 hz)

theorem independent : Injective (expansion A d) := by
  let _ : AddCommGroup (Jet (supported A)) := Finsupp.instAddCommGroup (ι := ℕ) (G := supported A)
  intro v w hw
  exact sub_eq_zero.mp (independent_zero A d he (v-w) (by rw [map_sub,hw,sub_self]))

end t9normalpow

/-!
## The normal derivative on a graph jet modulo the target coordinate
-/

section t9raw

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
  {F : FormalConnection.Flat R M} {g : R} (A : KM F g) (h : A.V 1 = ⊤)
variable (d : Derivation ℂ R R) {c : R} (he : d g = 1+c*g)
open Finsupp (single)
def raw (j : ℕ) : M →ₗ[R] Piece A 1 := (project A h).comp (Finsupp.lsingle j)

theorem down_raw (j : ℕ) (v : M) :
    g • raw A h (j+1) v = (↑(j+1):R) • raw A h j v := by
  change g • project A h (single (j+1) v) = _ • project A h (single j v)
  rw [source,lower,Nat.add_sub_cancel,map_smul]

def leadingTerm (c : R) (j : ℕ) (v : M) := F.apply d v - (c * ↑(j+1)) • v

include he in
theorem difference (j : ℕ) (v : M) :
    (connection A 1).apply d (raw A h j v) =
      raw A h j (leadingTerm (F := F) d c j v) - raw A h (j+1) v := by
  change project A h (along F g d (single j v)) = _
  rw [along_single,map_sub,map_smul,he,add_smul,one_smul,mul_smul]
  change raw A h j (F.apply d v) - (raw A h (j+1) v + c • g • raw A h (j+1) v) = _
  rw [down_raw,leadingTerm,map_sub,map_smul,mul_smul]
  abel

end t9raw

/-!
## Testing additive generation and weight shifts on individual terms
-/

section t9coeff

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  (e : Jet M →+ N) (P : ℤ → Submodule R M) (p : ℤ)

def columns := flag (fun j => P (p+j))
def rows := (columns P p).toAddSubgroup.map e

theorem add_one (j : ℕ) {v : M} (hv : v∈P (p+j)) : e (Finsupp.single j v) ∈ rows e P p := by
  refine ⟨_,fun a => ?_,rfl⟩
  by_cases h : j=a
  · subst a;simpa using hv
  simp [h]

theorem generate (A : AddSubgroup N) (he : ∀ (j : ℕ) v,v∈P (p+j)→ e (Finsupp.single j v) ∈ A) :
    rows e P p ≤ A := by
  rintro _ ⟨v,hv,rfl⟩
  rw [← Finsupp.sum_single v,Finsupp.sum,map_sum]
  exact A.sum_mem (fun j _ => he j (v j) (hv j))

theorem contains (he : Injective e) (v : Jet M) : e v∈ rows e P p ↔ ∀j : ℕ,v j ∈P (p+j) :=
  ⟨fun ⟨_w,h,eq⟩ => he eq ▸ h,fun h => ⟨v,h,rfl⟩⟩

end t9coeff

/-!
## The graph and the normal direction generate the same filtered pieces
-/

section t9families

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
  {F : FormalConnection.Flat R M} {g : R} (A : KM F g) (h : A.V 1 = ⊤)
variable (d : Derivation ℂ R R) {c : R} (he : d g = 1+c*g)
variable (P : ℤ → Submodule R M) (hp : Antitone P)
  (hd : ∀p,MapsTo (F.apply d) (P (p+1)) (P p))
def steps (p : ℤ) := (P p).map (sectionMap A h)
def rawRows (p : ℤ) := rows (project A h).toAddMonoidHom P p
def normalRows (p : ℤ) : AddSubgroup (Piece A 1) where
  carrier := {v | ∃ t : Jet (supported A), (∀ j : ℕ,t j∈steps A h P (p+j)) ∧ expansion A d t=v}
  zero_mem' := ⟨0,fun _ => Submodule.zero_mem _,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨u+v,fun j => Submodule.add_mem _ (hu j) (hv j),map_add _ _ _⟩
  neg_mem' := by
    let _ : AddCommGroup (Jet (supported A)) := Finsupp.instAddCommGroup (ι := ℕ) (G := supported A)
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨-v,fun j => ?_,map_neg _ _⟩
    obtain ⟨z,hz,he⟩ := hv j
    exact ⟨-z,(P _).neg_mem hz,(map_neg (sectionMap A h) z).trans (congrArg Neg.neg he)⟩


theorem in_raw (p : ℤ) (j : ℕ) {v : M} (hv : v∈P (p+j)) : raw A h j v ∈ rawRows A h P p :=
  add_one (project A h).toAddMonoidHom P p j hv

theorem in_normal (p : ℤ) (j : ℕ) (v : supported A) (hv : v∈steps A h P (p+j)) :
    normal A d j v ∈ normalRows A h d P p := by
  refine ⟨Finsupp.single j v,fun a => ?_,expand A d j v⟩
  by_cases h' : j=a
  · subst a;simpa using hv
  simp [h']

theorem lowers_normal (p : ℤ) : MapsTo ((connection A 1).apply d) (normalRows A h d P (p+1))
    (normalRows A h d P p) := by
  rintro _ ⟨v,hv,rfl⟩
  rw [expansion,Finsupp.liftAddHom_apply,Finsupp.sum,map_sum]
  refine (normalRows A h d P p).sum_mem (fun j _ => ?_)
  rw [← normal_next]
  exact in_normal A h d P p (j+1) (v j) (by rw [show p+↑(j+1)=p+1+j by omega];exact hv j)

include hp hd in
theorem lowers_leading (p : ℤ) (j : ℕ) (v : M) (hv : v∈P (p+1)) :
    leadingTerm (F := F) d c j v ∈ P p :=
  (P p).sub_mem (hd p hv) ((P p).smul_mem _ (hp (show p≤p+1 by omega) hv))

include hp hd he
theorem lowers_raw (p : ℤ) : MapsTo ((connection A 1).apply d) (rawRows A h P (p+1)) (rawRows A h P p) := by
  change rawRows A h P (p+1) ≤ (rawRows A h P p).comap ((connection A 1).apply d)
  refine generate (project A h).toAddMonoidHom P (p+1) _ fun j v hv => ?_
  change (connection A 1).apply d (raw A h j v) ∈ rawRows A h P p
  rw [difference A h d he]
  refine (rawRows A h P p).sub_mem (in_raw A h P p j ?_) (in_raw A h P p (j+1) ?_)
  · exact lowers_leading d P hp hd (p+j) j v (by rwa [show p+↑j+1=p+1+j by omega])
  rwa [show p+↑(j+1)=p+1+j by omega]

end t9families

end
end SharpPeriods.TransverseSpecialization
