module

public import PeriodBoundaryDual.Theorem

@[expose] public section

/-!
# Relative monodromy filtrations under any scalar multiple of a perfect transpose
-/

namespace SharpPeriods.BoundaryDualWeights

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## Transposing maps between two filtered quotients over a field
-/

section d23dual

open scoped Classical
open RelativeMonodromy (Relative upper lower)
variable {R M H:Type} [Field R] [AddCommGroup M] [Module R M] [AddCommGroup H] [Module R H]
  (f:H≃ₗ[R]Module.Dual R M) {N:Module.End R M} {L:Module.End R H}

abbrev ann (U:Submodule R M) := U.dualAnnihilator.comap f.toLinearMap

theorem test (U:Submodule R M) (y:H) : y∈ann f U ↔ ∀x∈U,f y x=0 := Submodule.mem_dualAnnihilator _
theorem first : ann f ⊤=⊥ := by
  apply bot_unique
  intro y hy
  exact f.injective ((LinearMap.ext fun x=>(test f _ y).mp hy x Submodule.mem_top).trans (map_zero f).symm)
theorem last : ann f ⊥=⊤ := by
  apply top_unique
  intro y _
  exact (test _ _ _).mpr (fun x hx=>by rw [show x=0 from hx,map_zero])
theorem anti {U V:Submodule R M} (h:U≤V) : ann f V≤ann f U :=
  Submodule.comap_mono (Submodule.dualAnnihilator_anti h)
theorem sum (U V:Submodule R M) : ann f (U⊔V)=ann f U⊓ann f V := by
  rw [ann,Submodule.dualAnnihilator_sup_eq,Submodule.comap_inf]
theorem meet (U V:Submodule R M) : ann f (U⊓V)=ann f U⊔ann f V := by
  rw [ann,Subspace.dualAnnihilator_inf_eq]
  refine le_antisymm ?_ (sup_le (Submodule.comap_mono le_sup_left) (Submodule.comap_mono le_sup_right))
  intro x hx
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp hx
  obtain ⟨v,rfl⟩ := f.surjective y
  obtain ⟨w,rfl⟩ := f.surjective z
  exact Submodule.mem_sup.mpr ⟨v,hy,w,hz,f.injective ((map_add _ _ _).trans he)⟩

theorem pullback (V:Submodule R M) (F:Module.End R M) :
    (V.comap F).dualAnnihilator = V.dualAnnihilator.map F.dualMap := by
  have he : (V.mkQ.comp F).ker=V.comap F := by rw [LinearMap.ker_comp,Submodule.ker_mkQ]
  rw [←he,←LinearMap.range_dualMap_eq_dualAnnihilator_ker,←LinearMap.dualMap_comp_dualMap,
    LinearMap.range_comp,LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.ker_mkQ]

variable {t:R} (ht:t≠0) (h:∀y x,f (L y) x=t*f y (N x))
include h in
theorem shift {U V:Submodule R M} (hv:MapsTo N U V) : MapsTo L (ann f V) (ann f U) := by
  intro y hy
  exact (test _ _ _).mpr fun x hx=>by rw [h,(test _ _ _).mp hy _ (hv hx),mul_zero]

include h ht in
theorem comap (V:Submodule R M) : ann f (V.comap N)=(ann f V).map L := by
  refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.mpr (shift f h (fun _ hx=>hx)))
  intro y hy
  change f y∈(V.comap N).dualAnnihilator at hy
  rw [pullback] at hy
  obtain ⟨x,hx,he⟩ := hy
  obtain ⟨v,rfl⟩ := f.surjective x
  refine ⟨t⁻¹ • v,(ann f V).smul_mem _ hx,f.injective ?_⟩
  apply LinearMap.ext
  intro z
  rw [h,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ ht]
  exact LinearMap.congr_fun he z

include h ht in
theorem onto {P Q U:Submodule R M} (hi:∀x∈P,N x∈U→x∈Q) {y:H} (hy:y∈ann f Q) :
    ∃z∈ann f U,L z-y∈ann f P := by
  have hm := anti f (U:=P⊓(U.comap N)) (fun x hx=>hi x hx.1 hx.2) hy
  rw [meet,comap f ht h] at hm
  obtain ⟨v,hv,_,⟨z,hz,rfl⟩,he⟩ := Submodule.mem_sup.mp hm
  exact ⟨z,hz,by rw [←he,show L z-(v+L z)= -v by abel];exact (ann f P).neg_mem hv⟩

include h ht in
theorem reflects {P U V:Submodule R M} (hs:∀x∈U,∃w∈P,N w-x∈V) {y:H}
    (hy:y∈ann f V) (hl:L y∈ann f P) : y∈ann f U := by
  apply (test _ _ _).mpr
  intro x hx
  obtain ⟨v,hv,he⟩ := hs x hx
  have hh := (test _ _ _).mp hl _ hv
  rw [h] at hh
  have hp := (test _ _ _).mp hy _ he
  rw [map_sub,sub_eq_zero] at hp
  exact hp.symm.trans ((mul_eq_zero.mp hh).resolve_left ht)

end d23dual

/-!
## Relative monodromy filtrations under any scalar multiple of a perfect transpose
-/

section d23rel

open scoped Classical
open RelativeMonodromy (Relative upper lower)
variable {R M H:Type} [Field R] [AddCommGroup M] [Module R M] [AddCommGroup H] [Module R H]
  (f:H≃ₗ[R]Module.Dual R M) {N:Module.End R M} {L:Module.End R H}

variable {l:ℕ} (W:Fin (l+1)→Submodule R M) (k:Fin l→ℤ) (B:ℤ→Submodule R M)
def centers (i:Fin l) := -k i.rev
def weights (i:Fin (l+1)) := ann f (W i.rev)
def filtration (j:ℤ) := ann f (B (-j-1))
theorem twice : centers (centers k)=k := by funext i;rw [centers,centers,Fin.rev_rev,neg_neg]

theorem upper_dual (i:Fin l) (u:ℤ) : upper (weights f W) (filtration f B) i u=ann f (lower W B i.rev (-u)) := by
  rw [upper,lower,filtration,weights,Fin.rev_succ,sum]
theorem lower_dual (i:Fin l) (u:ℤ) : lower (weights f W) (filtration f B) i u=ann f (upper W B i.rev (-u)) := by
  rw [upper,lower,filtration,weights,Fin.rev_castSucc,meet,show -(u-1)-1= -u by omega]

variable {t:R} (ht:t≠0) (h:∀y x,f (L y) x=t*f y (N x))
include h in
theorem power (n:ℕ) (y:H) (x:M) : f ((L^n) y) x=t^n*f y ((N^n) x) := by
  induction n generalizing x with
  | zero=>simp
  | succ n ih=>rw [pow_succ',Module.End.mul_apply,h,ih,←mul_assoc,←pow_succ',pow_succ N,Module.End.mul_apply]

include h ht in
theorem relative (hh:Relative N W k B) : Relative L (weights f W) (centers k) (filtration f B) := by
  constructor
  · exact fun _ _ he=>anti f (hh.monotone (by omega))
  · obtain ⟨a,ha⟩ := hh.last
    exact ⟨-a-1,by rw [filtration,show -(-a-1)-1=a by omega,ha,first]⟩
  · obtain ⟨a,ha⟩ := hh.first
    exact ⟨-a-1,by rw [filtration,show -(-a-1)-1=a by omega,ha,last]⟩
  · exact fun i=>shift f h (hh.stable i.rev)
  · intro j
    apply shift f h
    rw [show -j-1=(-(j-2)-1)-2 by omega]
    exact hh.move _
  · intro i n y
    rw [upper_dual,lower_dual,lower_dual,centers,show -(-k i.rev+n)=k i.rev-n by omega,
      show -(-k i.rev-n)=k i.rev+n by omega]
    exact reflects f (pow_ne_zero n ht) (power f h n) (hh.surjective i.rev n)
  intro i n y
  rw [upper_dual,upper_dual,lower_dual,centers,show -(-k i.rev+n)=k i.rev-n by omega,
    show -(-k i.rev-n)=k i.rev+n by omega]
  exact onto f (pow_ne_zero n ht) (power f h n) (hh.injective i.rev n)

include h in
theorem chain (hc:AdmissibleWeights.Chain N W k) : AdmissibleWeights.Chain L (weights f W) (centers k) :=
  ⟨by rw [weights,Fin.rev_zero,hc.last,first],by rw [weights,Fin.rev_last,hc.first,last],
    fun _ _ he=>anti f (hc.weights (Fin.rev_le_rev.mpr he)),
    fun _ _ he=>neg_le_neg (hc.centers (Fin.rev_le_rev.mpr he)),fun i=>shift f h (hc.stable i.rev)⟩

end d23rel

end
end SharpPeriods.BoundaryDualWeights
