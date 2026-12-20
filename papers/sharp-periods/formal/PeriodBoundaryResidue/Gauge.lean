module

public import PeriodBoundaryNearby.Theorem

@[expose] public section

/-!
# The unramified normalized lattice and its residual spectrum
-/

namespace SharpPeriods.BoundaryResidue

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## Boundary tests in arbitrary holomorphic gauges with nilpotent logarithmic residue
-/

section d24frame

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryFlag (Flags act)
open BoundaryPull (Nil)
open BoundaryCyclic (cover)
open BoundaryV (Specializable)
open BoundaryConnection (Lowers)
open AdmissibleWeights (Chain)
open BoundaryNearby (Has)
variable {r e l:ℕ} [NeZero e] {A:Sq K r} {F:ℤ→Submodule K (Row K r)}
  {W:Fin (l+1)→Submodule K (Row K r)} {k:Fin l→ℤ}

/-- No constancy requirement on the logarithmic matrix in the chosen frame. -/
structure Frame (A:Sq K r) (e:ℕ) [NeZero e] where
  U : Sq K r
  unit : IsUnit U
  B : Sq O r
  nil : IsNilpotent (B.map place.residue)
  equation : Horizontal ((cover e).apply A) (B.map inc) U

namespace Frame
variable (Q:Frame A e)
abbrev field (H:Submodule K (Row K r)) := act (right Q.U Q.unit) ((cover e).space H)
abbrev value (H:Submodule K (Row K r)) := place.limit (Q.field H)
abbrev matrix := Q.B.map place.residue
abbrev N := Q.matrix.vecMulLinear
abbrev normalized : Nil ((cover e).apply A) (domain Q.U) :=
  domain_normal Q.unit Q.equation (nil_labels Q.nil)

theorem dim (H:Submodule K (Row K r)) : Module.finrank K (Q.field H)=Module.finrank K H := by
  rw [field,act,LinearEquiv.finrank_map_eq,BoundaryPull.Change.space,BoundaryFlag.extend_rank]
theorem meet (H L:Submodule K (Row K r)) : Q.field (H⊓L)=Q.field H⊓Q.field L := by
  rw [field,show (cover e).space (H⊓L)=(cover e).space H⊓(cover e).space L from BoundaryFlag.extend_inf _ _ _,
    act,Submodule.map_inf _ (right Q.U Q.unit).injective]
theorem transversality {H L:Submodule K (Row K r)} (h:Lowers A H L) : MapsTo Q.N (Q.value H) (Q.value L) :=
  ((h.change (cover e)).gauge Q.unit Q.equation).residue
theorem flags (ht:Flags F W) : Flags (Q.field ∘ F) (Q.field ∘ W) :=
  BoundaryPull.flags (right Q.U Q.unit) ((cover e).flags ht)
theorem central (ht:Flags F W) : Flags (Q.value ∘ F) (Q.value ∘ W) :=
  BoundaryConnection.limit_flags (Q.flags ht)
def Ranks (F:ℤ→Submodule K (Row K r)) (W:Fin (l+1)→Submodule K (Row K r)) :=
  ∀i p,Module.finrank ℂ ↥(Q.value (F p)⊓Q.value (W i))=Module.finrank K ↥(F p⊓W i)

theorem first (ht:Flags F W) : BoundaryPull.Covered A F W ↔ Q.Ranks F W := by
  obtain ⟨ha,hm,hf,_,_,hw⟩ := Q.flags ht
  rw [BoundaryPull.covers ht (NeZero.pos e) ⟨_,Q.normalized⟩,BoundaryPull.check_iff Q.normalized,
    BoundaryPull.strict_iff Q.unit ((cover e).flags ht)]
  change BoundaryFlag.C1 O (Q.field ∘ F) (Q.field ∘ W) ↔ _
  rw [place.criterion _ _ ha hm hf hw]
  exact forall_congr' fun i=>forall_congr' fun p=>by
    change _=Module.finrank K ↥(Q.field (F p)⊓Q.field (W i)) ↔ _
    rw [←Q.meet,Q.dim];rfl

theorem chain (ht:Flags F W) (hw:∀i,Lowers A (W i) (W i)) (hk:Monotone k) : Chain Q.N (Q.value ∘ W) k :=
  ⟨(Q.central ht).2.2.2.2.1,(Q.central ht).2.2.2.2.2,(Q.central ht).2.1,hk,fun i=>Q.transversality (hw i)⟩
theorem nilpotent : IsNilpotent Q.N := by
  obtain ⟨b,hb⟩ := Q.nil
  exact ⟨b,by rw [N,matrix,BoundaryTransport.vec_pow,hb];exact LinearMap.ext fun v=>vecMul_zero v⟩

theorem second (h:Specializable A) (hc:Chain Q.N (Q.value ∘ W) k) :
    BoundaryNearby.C2 h W k ↔ ∃!M,RelativeMonodromy.Relative Q.N (Q.value ∘ W) k M := by
  have hw (i:Fin (l+1)) (v) : BoundaryEigen.read Q.unit v∈Q.value (W i) ↔
      v∈BoundaryEigen.space e (domain Q.U) (W i) := BoundaryEigen.read_mem _ _ _
  have he := BoundaryEigen.read_L e Q.unit Q.normalized Q.equation
  obtain ⟨hc',hn,ht,_⟩ := BoundaryNearby.transport (BoundaryEigen.read Q.unit) hc Q.nilpotent
    (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne e))) he hw
  exact (BoundaryNearby.pieces e Q.normalized W k hc' hn).symm.trans (ht.trans (BoundaryNearby.unique hc Q.nilpotent))
end Frame

end d24frame

/-!
## The unramified normalized lattice and its residual spectrum
-/

section d24one

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryFlag (Flags act)
open BoundaryPull (Nil)
open BoundaryCyclic (cover)
open BoundaryV (Specializable)
open BoundaryConnection (Lowers)
open AdmissibleWeights (Chain)
open BoundaryNearby (Has)
variable {r e l:ℕ} [NeZero e] {A:Sq K r} {F:ℤ→Submodule K (Row K r)}
  {W:Fin (l+1)→Submodule K (Row K r)} {k:Fin l→ℤ}

theorem one (x:K) : (cover 1).field x=x := by
  apply ((cover 1).rep (fn_rep x)).unique
  exact (fn_rep x).congr (.of_forall (fun z=>by change _=fn x (z^1);rw [pow_one]))
theorem apply_one : (cover 1).apply A=A := by
  rw [BoundaryPull.Change.apply,BoundaryPull.power_speed,Nat.cast_one,one_smul]
  ext i j;exact one _
theorem space_one (H:Submodule K (Row K r)) : (cover 1).space H=H := by
  apply Submodule.eq_of_le_of_finrank_eq _ (BoundaryFlag.extend_rank (cover 1).field.toRingHom H)
  apply Submodule.span_le.mpr
  rintro _ ⟨v,hv,rfl⟩
  change (fun i=>(cover 1).field (v i))∈H
  simp only [one]
  exact hv
def single {U:Sq K r} (hu:IsUnit U) {C:Sq O r} (hn:IsNilpotent (C.map place.residue))
    (ht:Horizontal A (C.map inc) U) : Frame A 1 :=
  ⟨U,hu,C,hn,by rwa [apply_one]⟩

theorem domain_map {U:Sq K r} (hu:IsUnit U) :
    (domain U).map (U.vecMulLinear.restrictScalars O)=standard r := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩; exact hx
  intro x hx
  obtain ⟨y,rfl⟩ := (right U hu).surjective x
  exact ⟨y,hx,rfl⟩

theorem identify {S:Set ℚ} (hs:Separate S) (h0:0∈S) {U:Sq K r} {B:Sq O r}
    (hu:IsUnit U) (he:Horizontal A (B.map inc) U) (hh:Labels S (B.map place.residue))
    {L:Submodule O (Row K r)} (hl:Nil A L) : Labels {0} (B.map place.residue) := by
  have hz : Normal (connection A) S L := by
    obtain ⟨q,hq,ht⟩ := hl.tame
    exact ⟨hl.finite,hl.full,q,fun a ha=>(show a=0 from hq a ha).symm ▸ h0,ht⟩
  have ht := (normalized hu he hh hs L).mp hz
  have hk := hl.tame.push (f:=U.vecMulLinear.restrictScalars O) (D:=connection (B.map inc)) rfl he.commutes
  rw [ht,domain_map hu] at hk
  exact (normal_iff B _).mp ⟨BoundaryLattice.finite _,BoundaryLattice.full _,hk⟩

end d24one

end
end SharpPeriods.BoundaryResidue
