module

public import PeriodSpecializationCenter.Model

@[expose] public section

/-!
# Reduction of an ordered polynomial expression
-/

namespace SharpPeriods.SpecializationCenter

open AlgebraicBundleGrowth Function

set_option autoImplicit false

noncomputable section

/-!
## Reduction of endomorphisms preserving a lattice
-/

section cResidual

namespace Reduction

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {R : Subring K} (L : Submodule R M)

def preserving : Subalgebra R (Module.End K M) where
  carrier := {f | ∀ v ∈ L, f v ∈ L}
  zero_mem' _ _ := L.zero_mem
  one_mem' _ h := h
  add_mem' h k _ he := L.add_mem (h _ he) (k _ he)
  mul_mem' h k _ he := h _ (k _ he)
  algebraMap_mem' a _ hv := L.smul_mem a hv

variable (p : ℕ)

def multiples : Submodule R L := LinearMap.range (p • (1 : Module.End R L))
abbrev Space := L ⧸ multiples L p
abbrev project : L →ₗ[R] Space L p := (multiples L p).mkQ

theorem zero (v : L) : project L p v = 0 ↔ ∃ w ∈ L, (v : M) = p • w := by
  rw [show project L p v = Submodule.Quotient.mk v from rfl,Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨w,h⟩
    exact ⟨w,w.prop,congrArg Subtype.val h.symm⟩
  · rintro ⟨w,hw,h⟩
    exact ⟨⟨w,hw⟩,Subtype.ext h.symm⟩

theorem killed (v : Space L p) : p • v = 0 := by
  obtain ⟨w,rfl⟩ := (multiples L p).mkQ_surjective v
  rw [← map_nsmul]
  exact (zero L p _).mpr ⟨w,w.prop,rfl⟩

def lift (f : preserving L) : Module.End R L := (f.val.restrictScalars R).restrict f.prop

def reduce (f : preserving L) : Module.End R (Space L p) :=
  (multiples L p).mapQ _ (lift L f) (by
    rintro _ ⟨v,rfl⟩
    exact ⟨lift L f v,(map_nsmul (lift L f) p v).symm⟩)

theorem apply (f : preserving L) (v : L) :
    reduce L p f (project L p v) = project L p (lift L f v) := rfl

theorem ext {f g : Module.End R (Space L p)} (h : ∀ v, f (project L p v) = g (project L p v)) : f = g :=
  LinearMap.ext fun x => by obtain ⟨y,rfl⟩ := (multiples L p).mkQ_surjective x; exact h y

def hom : preserving L →ₐ[R] Module.End R (Space L p) where
  toFun := reduce L p
  map_zero' := ext L p fun _ => (project L p).map_zero
  map_one' := ext L p fun _ => rfl
  map_mul' _ _ := ext L p fun _ => rfl
  map_add' f g := ext L p fun x => (project L p).map_add (lift L f x) (lift L g x)
  commutes' a := ext L p fun x => (project L p).map_smul a x

theorem natCast : (p : Module.End R (Space L p)) = 0 :=
  LinearMap.ext (killed L p)

end Reduction

end cResidual

/-!
## Frobenius powers are central in every residue module
-/

section cCommute

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K n M)

theorem bracket (i j : Symbol n) :
    ∃ c : ℤ, P.action i * P.action j - P.action j * P.action i = c := by
  have h (s t : Fin n) : ∃ c : ℤ, P.d s * P.x t - P.x t * P.d s = c := by
    change ∃ c : ℤ, Tower.bracket (P.d s) (P.x t) = c
    rw [P.dx]
    split
    · exact ⟨1,by rw [Int.cast_one]⟩
    · exact ⟨0,by rw [Int.cast_zero]⟩
  rcases i with (i|i) <;> rcases j with (j|j)
  · exact ⟨0,by rw [Int.cast_zero]; exact sub_eq_zero.mpr (P.xx i j).eq⟩
  · obtain ⟨c,hc⟩ := h j i
    exact ⟨-c,by rw [Int.cast_neg,← hc,neg_sub]; rfl⟩
  · exact h i j
  · exact ⟨0,by rw [Int.cast_zero]; exact sub_eq_zero.mpr (P.dd i j).eq⟩

theorem central {A : Type} [Ring A] {x y : A} {c : ℤ} (h : x*y-y*x=c) {p : ℕ} (hp : (p : A)=0) :
    Commute x (y^p) := by
  have hu (j : ℕ) : x*y^(j+1) - y^(j+1)*x = (j+1:ℕ) • ((c : A)*y^j) := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      calc
        _ = (x*y^(j+1)-y^(j+1)*x)*y + y^(j+1)*(x*y-y*x) := by
          rw [pow_succ,sub_mul,mul_sub,mul_assoc,mul_assoc,mul_assoc,sub_add_sub_cancel]
        _ = _ := by
          rw [ih,h,smul_mul_assoc,mul_assoc,← pow_succ,← (Int.cast_commute c (y^(j+1))).eq,
            add_nsmul _ (j+1) 1,one_nsmul]
  cases p with
  | zero => rw [pow_zero]; exact Commute.one_right x
  | succ p => exact sub_eq_zero.mp ((hu p).trans (by rw [nsmul_eq_mul,hp,zero_mul]))

namespace Reduction
variable {P} {R : Subring K} {L : Submodule R M} (h : Stable P R L) (p : ℕ)

def coord (i : Symbol n) : preserving L := ⟨P.action i,h i⟩
def action (i : Symbol n) := hom L p (coord h i)

theorem commute (i j : Symbol n) : Commute (action h p i) (action h p j ^ p) := by
  obtain ⟨c,hc⟩ := bracket P i j
  have he : coord h i * coord h j - coord h j * coord h i = c := Subtype.ext hc
  have ht := congrArg (hom L p) he
  rw [map_sub,map_mul,map_mul,map_intCast] at ht
  exact central ht (natCast L p)

end Reduction

end cCommute

/-!
## Reduction of an ordered polynomial expression
-/

section cReduce

namespace Reduction

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K n M}
  {R : Subring K} {L : Submodule R M} (h : Stable P R L) (p : ℕ)

def operator (s : Expr K (Symbol n)) (hs : s.defined R) : preserving L :=
  ⟨s.op P.action p,Expr.maps L h s hs p⟩

def value (s : Expr K (Symbol n)) (hs : s.defined R) : Module.End R (Space L p) :=
  hom L p (operator h p s hs)

theorem constant (a : R) (hs : (Expr.C (a : K) : Expr K (Symbol n)).defined R) :
    value h p _ hs = algebraMap R _ (a^p) := by
  rw [value,← (hom L p).commutes]
  congr 1

theorem variable' (i : Symbol n) (hs : (Expr.X i : Expr K (Symbol n)).defined R) :
    value h p _ hs = action h p i ^ p := by
  rw [action,← map_pow]
  rfl

variable {s t : Expr K (Symbol n)} (hs : s.defined R) (ht : t.defined R)

theorem add : value h p (s.add t) ((Expr.defined_add s t).mpr ⟨hs,ht⟩) =
    value h p s hs + value h p t ht := (hom L p).map_add (operator h p s hs) (operator h p t ht)

theorem mul : value h p (s.mul t) ((Expr.defined_mul s t).mpr ⟨hs,ht⟩) =
    value h p s hs * value h p t ht := (hom L p).map_mul (operator h p s hs) (operator h p t ht)

theorem vanishes (v : L) : value h p s hs (project L p v) = 0 ↔ ∃ w ∈ L, s.op P.action p v = p • w :=
  zero L p (lift L (operator h p s hs) v)

theorem commutes (i : Symbol n) : Commute (action h p i) (value h p s hs) := by
  induction s with
  | X j => rw [variable']; exact commute h p i j
  | C c =>
    rw [constant h p ⟨c,(Expr.defined_C c).mp hs⟩ hs]
    exact (Algebra.commutes _ _).symm
  | add s t ha hb =>
    obtain ⟨u,v⟩ := (Expr.defined_add s t).mp hs
    rw [add h p u v]
    exact (ha u).add_right (hb v)
  | mul s t ha hb =>
    obtain ⟨u,v⟩ := (Expr.defined_mul s t).mp hs
    rw [mul h p u v]
    exact (ha u).mul_right (hb v)

end Reduction

end cReduce

end
end SharpPeriods.SpecializationCenter
