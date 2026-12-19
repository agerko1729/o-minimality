module

public import PeriodDescent.Separable

@[expose] public section

/-!
# Global nilpotence descends along finite algebraic extensions
-/

namespace SharpPeriods.Descent

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The prime derivative of an algebraic coordinate
-/

section Prime

open SharpPeriods.Lattice Arithmetic Arithmetic.RowEquation Function

variable {R : Type*} [CommRing R] (D : RingDerivative R) {p : ℕ} (hp : p.Prime) (hz : (p:R) = 0)

def primeDiff : RingDerivative R where
  op := (D.op.toIntLinearMap^p).toAddMonoidHom
  product a b := by
    change (D.op.toIntLinearMap^p) (a*b) = (D.op.toIntLinearMap^p) a * b + a * (D.op.toIntLinearMap^p) b
    simp only [Module.End.pow_apply]
    exact D.prime_product hp hz a b

theorem primeDiff_eq (x : R) : (primeDiff D hp hz).op x = D.op^[p] x := Module.End.pow_apply _ _ _

variable {L : Type} [Field L] {ι : Type*} {H : Calculus L ι} {s : Set L} {T : Subring L} {i : ι}

def restricted (h : MapsTo (H.diff i) T T) := (RingDerivative.mk (H.diff i) (H.product i)).restrict T h

theorem Detects.prime (hT : s ⊆ T) (hi : MapsTo (H.diff i) T T) {x : T}
    (h : Detects H s x.val) (hp : p.Prime) : ((restricted hi).modPrime p).op^[p] (residue T p x) = 0 := by
  let A := restricted hi
  let B := A.modPrime p
  let U := primeDiff B hp (cast_zero T p)
  obtain ⟨_,he⟩ := h T hT
  rw [← primeDiff_eq B hp (cast_zero T p)]
  refine he _ _ U fun z hz => ?_
  have hh : A.op (A.op z) = 0 := Subtype.ext (hz i)
  have hh' : B.op^[2] (residue T p z) = 0 := by
    change B.op (B.op (residue T p z)) = 0
    rw [A.modPrime_map,A.modPrime_map,hh,map_zero]
  rw [primeDiff_eq]
  conv_lhs => enter [2]; rw [← Nat.sub_add_cancel hp.two_le]
  rw [iterate_add_apply,hh']
  exact iterate_fixed (map_zero _) _

variable {r : ℕ} (X : RowEquation R r)

include hp hz in
theorem prime_smul {a : R} (ha : X.E.op^[p] a = 0) (v : Fin r → R) :
    (X.op^p) (a • v) = a • (X.op^p) v := by
  let H := fun k (w : Fin r → R) => X.E.op^[k] a • w
  have h (k w) : X.row (H k w) = H k (X.row w) + H (k+1) w := by
    change X.op (X.E.op^[k] a • w) = X.E.op^[k] a • X.op w + X.E.op^[k+1] a • w
    rw [X.leibniz,iterate_succ_apply',add_comm]
  have hn (w : Fin r → R) : p • w = 0 := by ext; simp [nsmul_eq_mul,hz]
  have he := prime_rule X.row X.row H h hp hn v
  rw [Module.End.pow_apply,Module.End.pow_apply]
  change X.row^[p] (a • v) = a • X.row^[p] v
  simpa only [H,iterate_zero_apply,ha,zero_smul,add_zero] using he

include hp hz in
theorem powers_smul {a : R} (ha : X.E.op^[p] a = 0) (k : ℕ) (v : Fin r → R) :
    (X.op^(p*k)) (a • v) = a • (X.op^(p*k)) v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,add_comm (p*k),pow_add,Module.End.mul_apply,Module.End.mul_apply,ih,
      prime_smul hp hz X ha]

end Prime

/-!
## The scalar rule on integral rows modulo a prime
-/

section Prod

open SharpPeriods.Lattice Arithmetic Arithmetic.RowEquation Function

variable {L : Type} [Field L] {T : Subring L} {r p k : ℕ} {Y : RowEquation L r} (h : Y.Closed T)

include h in
theorem divide_smul {a : T} {b : Fin r} (hp : p.Prime)
    (he : ((Y.restrict h).reduced p).E.op^[p] (residue T p a) = 0)
    (hb : ∀ c : Fin r, ∃ x ∈ T, (Y.op^(p*k)) (Pi.single b 1) c = (p:L)*x) (c : Fin r) :
    ∃ x ∈ T, (Y.op^(p*k)) (a.val • Pi.single b 1) c = (p:L)*x := by
  let Z := Y.restrict h
  let W := Z.reduced p
  have hz : send (residue T p) ((Z.op^(p*k)) (Pi.single b 1)) = 0 := by
    have hu := (Y.inclusion h).powers (p*k) (Pi.single b 1)
    rw [send_basis] at hu
    funext i
    obtain ⟨x,hx,hv⟩ := hb i
    exact (residue_zero ..).mpr ⟨⟨x,hx⟩,Subtype.ext ((congrFun hu i).trans hv)⟩
  have hv : send (residue T p) ((Z.op^(p*k)) (a • Pi.single b 1)) = 0 := by
    rw [(Z.reduction p).powers,send_smul,powers_smul hp (cast_zero T p) W he,← (Z.reduction p).powers,hz,smul_zero]
  obtain ⟨x,hx⟩ := (residue_zero T p _).mp (congrFun hv c)
  have hu := (Y.inclusion h).powers (p*k) (a • Pi.single b 1)
  rw [send_smul,send_basis] at hu
  exact ⟨x,x.2,(congrFun hu.symm c).trans (congrArg Subtype.val hx)⟩

variable {M ι : Type*} [AddCommGroup M] [Module L M] {D : Calculus L ι}
  (B : Connection D M) (F : Basis L M r) (i : ι)

theorem Connection.eqn (a : M) (l : ℕ) : F ((B.op i)^[l] a) =
    ((ofField D (B.matrix F) i).op^l) (F a) := by
  rw [B.iterate,Module.End.pow_apply]
  rfl

theorem Connection.prime_mul {s : Set L} (hT : s ⊆ T) (hD : MapsTo (D.diff i) T T)
    (hA : ∀ a b, B.matrix F i a b ∈ T) (hp : p.Prime) (b : Fin r)
    (hb : ∀ c, ∃ x ∈ T, F ((B.op i)^[p*k] (vec F b)) c = (p:L)*x) {u : L} (hu : Detects D s u) (c : Fin r) :
    ∃ x ∈ T, F ((B.op i)^[p*k] (u • vec F b)) c = (p:L)*x := by
  let Y := ofField D (B.matrix F) i
  have hY : Y.Closed T := ⟨hD,hA⟩
  obtain ⟨hv,_⟩ := hu T hT
  let v : T := ⟨u,hv⟩
  have he := Detects.prime hT hD (x := v) hu hp
  simp only [B.eqn,vec,LinearEquiv.apply_symm_apply,map_smul] at hb ⊢
  exact divide_smul (a := v) hY hp he hb c

end Prod

/-!
## Global nilpotence descends along finite algebraic extensions
-/

section Transfer

open SharpPeriods.Lattice Arithmetic Horizontal.Principal
open scoped Classical

variable {L : Type} {M : Type*} [Field L] {n d r : ℕ} [Algebra (FunctionField n) L] {H : Calculus L (Fin n)}
  [AddCommGroup M] [Module L M] [Module (FunctionField n) M] [IsScalarTower (FunctionField n) L M]
  (E : Basis (FunctionField n) L d) (B : Connection H M) (F : Basis L M r) (h : Extends H ordinary)

/-- Restriction of scalars preserves global nilpotence for a
finite extension of the complex rational function field. No
integral basis, discriminant or prime exclusions need be given
in the target field. -/
theorem restrict_arithmetic (ha : B.Arithmetic F) : (B.restrict h).Arithmetic (induced E F) := by
  obtain ⟨_,⟨w,rfl⟩,hw⟩ := ha
  obtain ⟨s,hs,hd⟩ := detect_family (vec E) (fun _ => extension_detected E h _)
  let A := B.matrix F
  let V := range (fun y : Fin n × Fin r × Fin r => A y.1 y.2.1 y.2.2)
  obtain ⟨T,ht,hi,hm⟩ := stable_extension E h (s ∪ (w : Set L) ∪ V)
    ((hs.union w.finite_toSet).union (finite_range _))
  have hs' : s ⊆ T := fun _ hu => hm (Or.inl (Or.inl hu))
  have hw' : Subring.closure (w : Set L) ≤ T := Subring.closure_le.mpr fun _ hu => hm (Or.inl (Or.inr hu))
  have hA (i a b) : B.matrix F i a b ∈ T := hm (Or.inr ⟨(i,a,b),rfl⟩)
  obtain ⟨R,hr,he⟩ := exists_model E ht
  refine ⟨R,hr,?_⟩
  filter_upwards [hw] with p hW hp i
  obtain ⟨k,hk⟩ := hW hp i
  refine ⟨k,fun a b => ?_⟩
  have h' (q : Fin r) : ∃ x ∈ T, F ((B.op i)^[p*k] (vec F (block a))) q = (p:L)*x := by
    obtain ⟨x,hx,hh⟩ := hk (block a) q
    exact ⟨x,hw' hx,hh⟩
  obtain ⟨x,hx,hh⟩ := B.prime_mul F i hs' (hi i) (hA i) hp (block a) h' (hd (slot a)) (block b)
  refine ⟨E x (slot b),he x hx (slot b),?_⟩
  rw [induced_vec]
  change E (F ((B.op i)^[p*k] (vec E (slot a) • vec F (block a))) (block b)) (slot b) = _
  rw [hh,← nsmul_eq_mul,map_nsmul,Pi.smul_apply,nsmul_eq_mul]

theorem restrict_realization (ha : B.Arithmetic F) :
    ∃ P C, ∃ R : Realization (B.restrict h) (induced E F) P C,
      Nonempty (NilModel P C) ∧ Continuation.Uniform R.system P := by
  obtain ⟨P,C,R⟩ := exists_realization (B.restrict h) (induced E F)
  have h' := restrict_arithmetic E B F h ha
  exact ⟨P,C,R,R.nilModel h',R.uniform h'⟩

end Transfer

end
end SharpPeriods.Descent
