module

public import PeriodPureFamilies

@[expose] public section

/-! # Analytic covector coordinates from the flat cup pairing -/

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureDualRows
open Schemes (Space Point)
open GeometricPeriods (Pair Image)
open AlgebraicBundle (Op)
open DeligneStrata (Structure)
open DeligneSystems (travel)
open PureFamilies (Dual Pairs)
open CompactRows (Motion High Move Flat atDisc)
open ProperPrimitives (route)
open BoundaryInvariance (Frame)
open MixedComparison (V)
open RegularSections (Sect)
open Hodge (Vec)
open Matrix
open scoped Schemes AffineRings
variable {S X:Space}[Smooth S.hom]{P Q:Pair S}
  {M:Structure P}{N:Structure Q}{e:Dual P Q}(h:Pairs M N e)
  {n:ℕ} (B:Motion P X n) {d:ℤ}{D:PerversePeriods.Realization Q d}
  {c:ℝ}(u:Frame D c)

def read {r:ℕ}{x:Point S}(e:Dual P Q)(L:Vec r≃ₗ[ℂ]V Q x):V P x→ₗ[ℂ]Vec r:=
  LinearMap.pi fun j=>e x (L (Pi.single j 1))

theorem read_dot {r:ℕ}{x:Point S}(e:Dual P Q)(L:Vec r≃ₗ[ℂ]V Q x)(v:V P x)(w:Vec r):
    w ⬝ᵥ read e L v=e x (L w) v:=by
  let f:Vec r→ₗ[ℂ]ℂ:=((e x).toLinearMap.flip v).comp L.toLinearMap
  change ∑j,w j * f (Pi.single j 1)=f w
  rw [show (∑j,w j * f (Pi.single j 1))=∑j,w j • f (Pi.single j 1) from rfl]
  simp only [←map_smul,←Pi.single_smul]
  simp only [smul_eq_mul,mul_one,←map_sum,Finset.univ_sum_single]

theorem read_inj {r:ℕ}{x:Point S}(e:Dual P Q)(L:Vec r≃ₗ[ℂ]V Q x):Injective (read e L):=by
  intro v w j
  have:=RationalHodge.finite (P.lattice.full x)
  apply (Module.evalEquiv ℂ (V P x)).injective
  ext f
  obtain ⟨z,rfl⟩:=(L.trans (e x)).surjective f
  exact (read_dot e L _ z).symm.trans ((congrArg (z ⬝ᵥ ·) j).trans (read_dot e L _ z))

include h in
theorem germ {x:Point S}(v:Sect P)(w:Sect Q)(a:v∈P.germs x)(b:w∈Q.germs x):
    ∀ᶠy in 𝓝 x,e y (w y) (v y)=e x (w x) (v x):=by
  obtain ⟨U,u,q⟩:=a
  obtain ⟨T,t,r⟩:=b
  filter_upwards [(RelativeBetti.contracts_scheme S).joins x (U∩T) (inter_mem u t)] with y k
  obtain ⟨γ,l⟩:=k
  rw [DeligneSystems.constant γ q (fun j=>(l j).1),DeligneSystems.constant γ r (fun j=>(l j).2),h.flat]

variable (E:Image Q)(C:AlgebraicBundle.Chart E.M)
abbrev row (e:Dual P Q)(v:Sect P)(j:Fin C.r)(x:RationalEtale.Pt C.ring):=
  read e (BoundaryMixed.read E C x).symm (v (Op.point C.U x)) j

variable (v:Sect P){q:RationalEtale.Pt C.ring}(a:RationalSections.Local C.t q)
local notation "x₀" => Op.point C.U q
local notation "w₀" => RationalEtale.coords C.t q

include h in
theorem flat (t:v∈P.germs x₀)(j:Fin C.r):AnalyticAt ℂ (row E C e v j ∘ a.g) w₀:=by
  have sys:=RelativeBetti.Local.system Q.space Q.degree Q.stable (RelativeBetti.contracts_scheme S).joins
  choose g b l using fun i:Fin C.r=>sys.onto x₀ ((BoundaryMixed.read E C q).symm (Pi.single i 1))
  let A:RationalFunctions.V C.n→Matrix (Fin C.r) (Fin C.r) ℂ:=fun y i k=>RegularSections.row E C (g i) k (a.g y)
  have s (i k):AnalyticAt ℂ (fun y=>A y i k) w₀:=RegularSections.flat E C (g i) a (b i) k
  have r:A w₀=1:=by
    ext i k
    rw [show A w₀ i k=RegularSections.row E C (g i) k q by simp [A,a.center],RegularSections.row,l,LinearEquiv.apply_symm_apply]
    simp [Pi.single_apply,Matrix.one_apply,eq_comm]
  let f (i:Fin C.r):=e x₀ (g i x₀) (v x₀)
  let z y k:=row E C e v k (a.g y)
  have k:∀ᶠy in 𝓝 w₀,(A y).mulVec (z y)=f:=by
    filter_upwards [(RegularSections.track E C a).eventually (eventually_all.mpr (fun i=>germ h v (g i) t (b i)))] with y i
    funext w
    let U:=BoundaryMixed.read E C (a.g y)
    change (U (g w _)) ⬝ᵥ read e U.symm (v _)=_
    rw [read_dot,U.symm_apply_apply]
    exact i w
  exact RationalSections.analytic_solve (f:=fun _=>f) (u:=z) s (by rw [r,Matrix.det_one];exact one_ne_zero)
    (fun _=>analyticAt_const) k j
end SharpPeriods.PureDualRows
end

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureDualRows
open Schemes (Space Point)
open GeometricPeriods (Pair Image)
open AlgebraicBundle (Op)
open DeligneStrata (Structure)
open DeligneSystems (travel)
open PureFamilies (Dual Pairs)
open CompactRows (Motion High Move Flat atDisc)
open ProperPrimitives (route)
open BoundaryInvariance (Frame)
open MixedComparison (V)
open RegularSections (Sect)
open Hodge (Vec)
open Matrix
open scoped Schemes AffineRings
variable {S X:Space}[Smooth S.hom]{P Q:Pair S}
  {M:Structure P}{N:Structure Q}{e:Dual P Q}(h:Pairs M N e)
  {n:ℕ} (B:Motion P X n) {d:ℤ}{D:PerversePeriods.Realization Q d}
  {c:ℝ}(u:Frame D c)

variable (E:Image Q)(C:AlgebraicBundle.Chart E.M)(v:Sect P)
theorem decompose (p : Fin n → Point X → ℂ) (y : RationalEtale.Pt C.ring) (i : Fin C.r) :
    row E C e v i y=row E C e (B.adjust v p) i y+
      ∑ j,route B.b p (Op.point C.U y) j*row E C e (B.column (Pi.single j 1)) i y := by
  let a := route B.b p (Op.point C.U y)
  let t := (read e (BoundaryMixed.read E C y).symm).comp (B.shift (Op.point C.U y))
  have eq : t a=∑ j,a j • t (Pi.single j 1) := by
    simp only [←map_smul,←Pi.single_smul,smul_eq_mul,mul_one,←map_sum,Finset.univ_sum_single]
  have b := congrFun eq i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at b
  change _=read e (BoundaryMixed.read E C y).symm (v _-B.shift _ a) i+∑ j,a j * t (Pi.single j 1) i
  rw [map_sub,Pi.sub_apply,←b];exact (sub_add_cancel _ _).symm

include h in
set_option maxHeartbeats 800000 in
theorem interior [Smooth X.hom] (t : B.Follows v) (i : Fin C.r) :
    RationalSections.Holomorphic C.t (row E C e v i) := by
  intro y
  obtain ⟨u⟩ := RationalMorphism.inverse C y
  obtain ⟨f,g,hf⟩ := t
  obtain ⟨A,k,a⟩ := ProperPrimitives.interior f B.b g (Op.point C.U y)
  let z := RationalEtale.coords C.t y
  have c : RationalMorphism.track C u z=Op.point C.U y := congrArg (Op.point C.U) u.center
  have b (j : Fin n) : AnalyticAt ℂ (fun w => route B.b A.p (Op.point C.U (u.g w)) j) z :=
    analyticAt_pi_iff.mp (a _ z (RationalMorphism.probe C u) c) j
  have r := flat h E C _ u (show B.adjust v A.p∈P.germs _ from ⟨_,k,hf A⟩) i
  have s (j : Fin n) := flat h E C (B.column (Pi.single j 1)) u ⟨_,univ_mem,B.flat _⟩ i
  refine ⟨u,(r.add (Finset.analyticAt_fun_sum Finset.univ (fun j _ => (b j).mul (s j)))).congr ?_⟩
  exact .of_forall fun w => (decompose B E C v A.p (u.g w) i).symm

end SharpPeriods.PureDualRows
