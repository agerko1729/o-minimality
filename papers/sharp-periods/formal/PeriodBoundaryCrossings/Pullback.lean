module

public import PeriodBoundaryResidue.Theorem

@[expose] public section

/-!
# The pullback has logarithmic residue equal to the weighted sum of the normal residues
-/

namespace SharpPeriods.BoundaryCrossings

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## Algebraic logarithmic systems on smooth coordinate charts
-/

section d25data

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz)
open RationalEtale (Pt)
variable {R:Type} [CommRing R] [Algebra ℂ R] {n r:ℕ}

abbrev incl : O→ₐ[ℂ]K := IsScalarTower.toAlgHom ℂ O K
def zeroAt : O→ₐ[ℂ]ℂ where
  __ := place.residue
  commutes' _ := rfl
abbrev DiscPoint (R:Type) [CommRing R] [Algebra ℂ R] := R→ₐ[ℂ]O
abbrev center (p:DiscPoint R) := zeroAt.comp p
abbrev puncture (p:DiscPoint R) := incl.comp p

/-- The matrix of the connection along each logarithmic coordinate field. -/
structure System (R:Type) [CommRing R] [Algebra ℂ R] (n r:ℕ) where
  u : Fin n → R
  d : Fin n → Derivation ℂ R R
  coordinates : Variation.Coordinates u d
  marks : Finset (Fin n)
  C : Fin n → Sq R r

namespace System
variable (S:System R n r) (x:Pt R) (m:Fin n→ℕ)
def den (i:Fin n) := if i∈S.marks then S.u i else 1
def product := ∏i,S.den i
def Flat := ∀i j:Fin n,
  S.den i • (S.C j).map (S.d i) - S.den j • (S.C i).map (S.d j)=S.C i*S.C j-S.C j*S.C i
def Nil := ∀(x:Pt R)(i:Fin n),x (S.den i)=0→IsNilpotent ((S.C i).map x)
def Contact := ∀i,0<m i ↔ x (S.den i)=0
def residue : Sq ℂ r := ∑i,(m i:ℂ) • (S.C i).map x

theorem commute (hf:S.Flat) (i j:Fin n) (hi:x (S.den i)=0) (hj:x (S.den j)=0) :
    Commute ((S.C i).map x) ((S.C j).map x) := by
  have ht : ((S.C i*S.C j-S.C j*S.C i).map x)=0 := by
    rw [←hf]
    ext a b
    simp only [Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,map_mul,hi,hj,zero_mul,
      sub_self,Matrix.zero_apply]
  rw [Matrix.map_sub _ (map_sub _),Matrix.map_mul,Matrix.map_mul,sub_eq_zero] at ht
  exact ht

theorem nilpotent (hf:S.Flat) (hg:S.Nil) (hm:S.Contact x m) : IsNilpotent (S.residue x m) := by
  apply Commute.isNilpotent_sum
  · intro i _
    by_cases hi:m i=0
    · rw [hi,Nat.cast_zero,zero_smul];exact IsNilpotent.zero
    exact (hg _ _ ((hm i).mp (Nat.pos_of_ne_zero hi))).smul _
  intro i j _ _
  by_cases hi:m i=0
  · rw [hi,Nat.cast_zero,zero_smul];exact Commute.zero_left _
  by_cases hj:m j=0
  · rw [hj,Nat.cast_zero,zero_smul];exact Commute.zero_right _
  exact ((S.commute x hf i j ((hm i).mp (Nat.pos_of_ne_zero hi)) ((hm j).mp (Nat.pos_of_ne_zero hj))).smul_left _).smul_right _

variable (p:DiscPoint R)
def Good (a:R→ₐ[ℂ]K) := a S.product≠0
def Order := ∀i,∃v:Oˣ,p (S.den i)=v*X^(m i)

theorem good_iff {a:R→ₐ[ℂ]K} : S.Good a ↔ ∀i,a (S.den i)≠0 := by
  simp only [Good,product,map_prod,Finset.prod_ne_zero_iff,Finset.mem_univ,forall_true_left]
theorem contact (hm:S.Order m p) : S.Contact (center p) m := by
  intro i
  obtain ⟨v,hv⟩ := hm i
  change 0<m i ↔ place.residue (p (S.den i))=0
  rw [hv,map_mul,map_pow,show place.residue X=0 from rfl]
  cases m i with
  | zero=>simp [(v.isUnit.map place.residue).ne_zero]
  | succ _=>simp
theorem orders : S.Good (puncture p) ↔ ∃m:Fin n→ℕ,S.Order m p := by
  rw [good_iff]
  constructor
  · intro hv
    choose k u hu using fun i=>factor (show p (S.den i)≠0 from fun hh=>hv i (by rw [AlgHom.comp_apply,hh,map_zero]))
    exact ⟨k,fun i=>⟨u i,hu i⟩⟩
  rintro ⟨m,hm⟩ i
  obtain ⟨v,hv⟩ := hm i
  change inc (p (S.den i))≠0
  rw [hv,map_mul,map_pow]
  exact mul_ne_zero (v.isUnit.map inc).ne_zero (pow_ne_zero _ nz)
end System

end d25data

/-!
## The pullback has logarithmic residue equal to the weighted sum of the normal residues
-/

section d25pull

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz)
open RationalEtale (Pt)
variable {R:Type} [CommRing R] [Algebra ℂ R] {n r:ℕ}

theorem euler_inc (x:O) : euler.op (inc x)=inc (X*(derivative 0).op x) := by
  rw [map_mul,←differential_inc];rfl
theorem dlog {a:O} {k:ℕ} (v:Oˣ) (h:a=v*X^k) :
    ∃b:O,inc b=euler.op (inc a)/inc a ∧ place.residue b=k := by
  have ha : inc a=inc (v:O)*t^k := by rw [h,map_mul,map_pow]
  have hn : inc a≠0 := by rw [ha];exact mul_ne_zero (v.isUnit.map inc).ne_zero (pow_ne_zero _ nz)
  refine ⟨(k:O)+X*(derivative 0).op v*(↑v⁻¹:O),?_,?_⟩
  · apply (eq_div_iff hn).mpr
    rw [ha,euler.product,BoundaryPull.euler_pow,euler_inc,map_add,map_natCast,map_mul inc (_*_),
      add_mul,mul_assoc,←mul_assoc (inc (↑v⁻¹:O)),←map_mul,Units.inv_mul,map_one,one_mul]
    ring
  rw [map_add,map_natCast,map_mul,map_mul,show place.residue X=0 from rfl,zero_mul,zero_mul,add_zero]

namespace System
variable (S:System R n r) (a:R→ₐ[ℂ] K)
def rate (i:Fin n) := euler.op (a (S.u i)) / a (S.den i)
def matrix : Sq K r := ∑i,S.rate a i • (S.C i).map a

variable {m:Fin n→ℕ} {p:DiscPoint R}
theorem coefficient (hm:S.Order m p) (i:Fin n) :
    ∃b:O,inc b=S.rate (puncture p) i ∧ place.residue b=m i := by
  obtain ⟨v,hv⟩ := hm i
  by_cases he:i∈S.marks
  · rw [den,ite_eq_left he] at hv
    rw [rate,den,ite_eq_left he]
    exact dlog v hv
  have hi : m i=0 := Nat.eq_zero_of_not_pos (fun hl=>by
    have hh := (S.contact m p hm i).mp hl
    rw [den,ite_eq_right he,map_one] at hh
    exact one_ne_zero hh)
  rw [rate,den,ite_eq_right he,map_one,div_one,hi]
  exact ⟨_,(euler_inc _).symm,by rw [map_mul,show place.residue X=0 from rfl,zero_mul,Nat.cast_zero]⟩

theorem pull (hm:S.Order m p) :
    ∃B:Sq O r, B.map inc=S.matrix (puncture p) ∧ B.map place.residue=S.residue (center p) m := by
  choose b hb hb' using S.coefficient hm
  refine ⟨∑i,b i • (S.C i).map p,?_,?_⟩
  · ext i j
    simp only [matrix,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,hb]
    rfl
  ext i j
  simp only [residue,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,hb']
  rfl

theorem frame (hf:S.Flat) (hg:S.Nil) (hm:S.Order m p)
    {A:Sq K r} {U:Sq K r} (hu:IsUnit U) (ht:Horizontal A (S.matrix (puncture p)) U) :
    ∃Q:BoundaryResidue.Frame A 1,Q.U=U ∧ Q.matrix=S.residue (center p) m := by
  obtain ⟨B,hb,he⟩ := S.pull hm
  exact ⟨BoundaryResidue.single hu (he.symm ▸ S.nilpotent _ _ hf hg (S.contact m p hm)) (hb.symm ▸ ht),rfl,he⟩
end System

end d25pull

end
end SharpPeriods.BoundaryCrossings
