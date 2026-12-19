module

public import J2.ThreeEightyFour.TwelveMacaulay

/-! # Evaluating the three homogeneous constraints on the original coefficient vector -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve.Project
open Polynomial Check.Box Trio

variable {K : Type*} [Field K] {A L M B R T : K[X]} {a b c d u v w x y z : K}

theorem param_value (p : Trio K) (v : K) : values ⟨p.lo,p.mid,p.hi,v⟩ param = p := rfl

variable [CharP K 31]

theorem square_eval (h : System31 (cubic a b d) (cubic (a+1) b (d+v))) (p : Trio K) :
    values ⟨p.lo,p.mid,p.hi,v⟩ square = squareRow a b d v p := by
  obtain ⟨hg,ha,hb,hd⟩ := in_env h p.lo p.mid p.hi
  have ht := triple hg sqE_test
  have hu := triple hg fourE_test
  have hw := triple hg fiveE_test
  have hl := triple hg weightE_test
  have hp := triple hg squareP_test
  have hs := triple hg square_test
  simp only [mul,val_prod,val_delta,val_first,Form.eval_add,Window.lit1,
    Form.eval_fourth,ha,hb,hd,param_value] at ht hu hw hl hp hs
  rw [← hs,← hp,← hl,← hw,← hu,← ht]
  rfl

theorem det_eval (h : System31 (cubic a b d) (cubic (a+1) b (d+v))) (p : Trio K) :
    Form.eval ⟨p.lo,p.mid,p.hi,v⟩ cubicDet = directionRow a b d v p := by
  obtain ⟨hg,ha,hb,hd⟩ := in_env h p.lo p.mid p.hi
  have hu := triple hg factorU_test
  have ht := triple hg primeU_test
  have hl := triple hg lead_test
  have hr := triple hg trail_test
  have hm := triple hg middle_test
  have hh := triple hg high_test
  have he := checked hg cubicDet_test
  simp only [mult,val_prod,val_plus,val_minus,val_scale,val_det,val_delta,val_first,val_second,
    val_indet,val_slope,Form.eval_add,Form.eval_fourth,Window.lit0,Window.lit1,Window.lit2,
    ha,hb,hd,param_value] at hu ht hl hr hm hh he
  rw [← he,← hh,← hm,← hr,← hl,← ht,← hu]
  rfl

theorem impossible {e : Env K} (h : Zeroes e constraints) :
    e.x = 0 ∧ e.y = 0 ∧ e.z = 0 := by
  have hx : Form.eval e (Form.power .fst 5) = 0 :=
    (h.infer_rows (by decide) (by decide) lo_test).1
  have hy : Form.eval e (Form.power .snd 5) = 0 :=
    (h.infer_rows (by decide) (by decide) mid_test).1
  have hz : Form.eval e (Form.power .third 5) = 0 :=
    (h.infer_rows (by decide) (by decide) hi_test).1
  rw [Form.eval_power, Form.eval_fst] at hx
  rw [Form.eval_power, Form.eval_snd] at hy
  rw [Form.eval_power, Form.eval_third] at hz
  exact ⟨eq_zero_of_pow_eq_zero hx,eq_zero_of_pow_eq_zero hy,eq_zero_of_pow_eq_zero hz⟩

theorem exclude (h : System31 (cubic a b d) (cubic (a+1) b (d+v))) : False := by
  obtain ⟨p,hp,h₁,h₂,h₃⟩ := obstruction h
  have hg := (in_env h p.lo p.mid p.hi).1
  rw [← square_eval h p] at h₁ h₂
  rw [← det_eval h p] at h₃
  have hm : Zeroes (⟨p.lo,p.mid,p.hi,v⟩ : Env K) constraints := ⟨h₁,h₂,h₃,hg,trivial⟩
  obtain ⟨h₀,h₁,h₂⟩ := impossible hm
  exact hp.elim (fun f => f h₀) (fun e => e.elim (fun f => f h₁) (fun f => f h₂))

end J2.ThreeEightyFour.Twelve.Project
