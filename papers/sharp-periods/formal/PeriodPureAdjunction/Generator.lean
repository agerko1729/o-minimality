module

public import PeriodPureAdjunction.Field

@[expose] public section

/-! # A regular Kähler generator across ramification points -/

noncomputable section

open Function Set
open scoped Classical
namespace SharpPeriods.PureAdjunction
open Polynomial PureCurve
variable {R S:Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (B:Generator ℂ R) (f:Polynomial R)

abbrev δ := KaehlerDifferential.D ℂ (A f)
def α := KaehlerDifferential.map ℂ ℂ R (A f) B.form
def β := δ f (y f)

theorem diff_C (r:R) : δ f (c f r)=c f (B.D r) • α B f := by
  change KaehlerDifferential.D _ _ (algebraMap R (A f) r) = _
  rw [←KaehlerDifferential.map_D ℂ ℂ,B.expands,map_smul]
  exact (IsScalarTower.algebraMap_smul (A f) (B.D r) _).symm

theorem diff (p:R[X]) : δ f (q f p)=q f (dx B p) • α B f+q f (dy R p) • β f :=
  chain B (δ f) (q f) (α B f) (β f) (diff_C B f) rfl p

theorem relation : fx B f • α B f= -fy f • β f := by
  have h:=diff B f f
  rw [q_f,map_zero] at h
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h.symm

theorem D_eval (z:A f) : (D B f).liftKaehlerDifferential (δ f z)=D B f z :=
  DFunLike.congr_fun (D B f).liftKaehlerDifferential_comp z

theorem D_alpha : (D B f).liftKaehlerDifferential (α B f)=fy f := by
  have eq (w:DeRham.One ℂ R) : (D B f).liftKaehlerDifferential
      (KaehlerDifferential.map ℂ ℂ R (A f) w)=c f (B.D.liftKaehlerDifferential w)*fy f := by
    induction w using DeRham.one_induction
    · rename_i z
      rw [KaehlerDifferential.map_D,B.evaluation]
      exact (D_eval B f (c f z)).trans (D_c B f z)
    · simp
    · rename_i v w a b
      simp only [map_add,a,b,add_mul]
    rename_i r v h
    rw [map_smul,←IsScalarTower.algebraMap_smul (A f) r,map_smul,h,map_smul,smul_eq_mul,
      smul_eq_mul,map_mul,mul_assoc];rfl
  rw [α,eq,B.evaluates,map_one,one_mul]

def Regular := ∃u v:A f,u*fx B f+v*fy f=1

theorem generator (h:Regular B f) : ∃G:Generator ℂ (A f),G.D=D B f := by
  obtain ⟨u,v,eq⟩:=h
  let a:=v • α B f-u • β f
  have t:(D B f).liftKaehlerDifferential a=1:=by
    rw [show a=_ from rfl,map_sub,map_smul,map_smul,D_alpha,β,D_eval,D_y,smul_eq_mul,smul_eq_mul]
    linear_combination eq
  have e:fy f • a=α B f:=by
    dsimp only [a]
    rw [smul_sub,smul_comm (fy f) u,←neg_neg (fy f • β f),←neg_smul,←relation B f,smul_neg,sub_neg_eq_add,
      ←mul_smul,←mul_smul,←add_smul,add_comm,mul_comm (fy f),eq,one_smul]
  have d:fx B f • a= -β f:=by
    dsimp only [a]
    rw [smul_sub,smul_comm (fx B f) v,relation,←mul_smul,←mul_smul,←sub_smul]
    rw [show v* -fy f-fx B f*u= -1 by linear_combination -eq,neg_one_smul]
  refine ⟨⟨D B f,a,t,?_⟩,rfl⟩
  intro z
  obtain ⟨p,rfl⟩:=onto f z
  change δ f (q f p)=_
  rw [diff,derivative_eq,sub_smul,mul_comm (fy f),mul_comm (fx B f),mul_smul,mul_smul,e,d,smul_neg,sub_neg_eq_add]

def gen (h:Regular B f) := (generator B f h).choose

theorem gen_eq (h:Regular B f) : (gen B f h).D=D B f := (generator B f h).choose_spec

end SharpPeriods.PureAdjunction
