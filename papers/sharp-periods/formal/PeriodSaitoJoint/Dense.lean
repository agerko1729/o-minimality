module

public import PeriodSaitoJoint.Disc
public import PeriodBoundaryDense

@[expose] public section

/-!
# Joint comparison on a Zariski dense open suffices for every boundary disc
-/

noncomputable section

namespace SharpPeriods.SaitoJoint

open Set Function Filter AlgebraicGeometry GeometricPeriods
open MixedProducts (Generates Separates To From)
open SaitoDetection (domain frame coordinates Morphism Compares)
open SaitoDegree (data)
open BoundaryInvariance (Frame pointOf)
open BoundaryProjection.Map (Relates)
open RelativeBetti.Monodromy (upper punctured)
open RelativeBetti.DiscMonodromy (Near Meromorphic)
open Schemes (Space Point)
open scoped Classical Topology BigOperators Schemes
set_option autoImplicit false
variable {S : Space} [Smooth S.hom] {ι : Type} [Fintype ι] {r c : ℝ}
  (x : C(punctured r,Point S)) {e : ℕ} {he : 0<e} {z : ℂ}

variable (A : System S) (B : ι → System S)
  (u : Frame A.D c) (v : ∀i,Frame (B i).D c)
  (U : u.Chart he {0}) (Y : ∀i,(v i).Chart he {0})

open AlgebraicBundle.Arc (logCoord)
def Along := ∀ᶠ w : ℂ in 𝓝[≠] 0,∀h:w∈punctured r,Compared A B (x ⟨w,h⟩)

theorem high (b c : ℝ) (W : Set ℂ) (w : W.Countable) :
    ∃ z∈Hodge.upper,z∉W ∧ (logCoord c z).re<b := by
  let v := (|c-b|+1)/(2*Real.pi)
  have hv : 0<v := div_pos (by positivity) (by positivity)
  let f : ℂ → ℂ := fun z => z+(v:ℂ)*Complex.I
  obtain ⟨z,p,m⟩ := HodgeIncidence.outside (w.preimage (f:=f) (fun _ _ => add_right_cancel))
  change 0<z.im at p
  have h : (f z).im=z.im+v := by simp [f]
  refine ⟨f z,show 0<(f z).im by rw [h];exact add_pos p hv,m,?_⟩
  have k : 2*Real.pi*v=|c-b|+1 := mul_div_cancel₀ _ (by positivity)
  have t := mul_lt_mul_of_pos_left (lt_add_of_pos_left v p) (by positivity : 0<2*Real.pi)
  rw [k] at t
  have a : (logCoord c (f z)).re=c-2*Real.pi*(z.im+v) := by
    simp [logCoord,Exponential.turn,Complex.mul_re,Complex.mul_im,h,sub_eq_add_neg]
  rw [a]
  linarith only [le_abs_self (c-b),t]

theorem local_disc (g : Meromorphic x) (p : Along x A B) (t : ∀i,(B i).Pass x) : A.Pass x := by
  obtain ⟨c,u,v,h,q⟩ := frames x A B g
  obtain ⟨e,w,⟨U⟩,⟨Y⟩⟩ := common A B u v
  obtain ⟨b,m⟩ := (CurveTest.small (p.and (h.and (BoundaryDisc.near (c:=r))))).exists
  obtain ⟨z,j,k,l⟩ := high b c _ (good A B u v U Y)
  obtain ⟨s',d,y⟩ := m (Complex.exp (logCoord c z)) (Complex.exp_ne_zero _) (by rwa [Complex.norm_exp,Real.exp_lt_exp])
  have a := s' y
  rw [d y] at a
  exact one x A B u v U Y h q j (not_not.mp k) a t

theorem dense (W : Set S.left) (o : IsOpen W) (d : Dense W)
    (p : ∀b,Schemes.origin b∈W → Compared A B b) (t : ∀i,(B i).Both) : A.Both := by
  have h (J : AlgebraicBundle.Chart A.D.image.M) (b : ℝ) (G : CurveTest.Arc J.ring b)
      (s : BoundaryDense.On A.D J W b G) : BoundaryNearby.GoodF A.T A.D J G.germ ∧ BoundaryNearby.GoodN A.T A.D J G.germ := by
    let y := RelativeBetti.Monodromy.algebraic J.U G
    have l : Along y A B := ((BoundaryDense.located A.D J W o b G).mp s).mono (fun _ z _ => p _ z)
    have v := BoundaryTesting.meromorphic J.U G
    have a := local_disc y A B v l (fun i => t i _ y v)
    have q := BoundaryNearby.disc A.T A.D A.accepted J _ y (BoundaryTesting.near J.U G)
    exact ⟨q.1.mp a.1,q.2.mp a.2⟩
  have j := BoundaryDense.criterion A.T A.D A.accepted W o d
  exact fun b y g => ⟨j.1.mpr (fun J r G m => (h J r G m).1) b y g,j.2.mpr (fun J r G m => (h J r G m).2) b y g⟩


end SharpPeriods.SaitoJoint
