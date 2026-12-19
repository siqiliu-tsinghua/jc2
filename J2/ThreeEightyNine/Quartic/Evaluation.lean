module

public import J2.ThreeEightyNine.Quartic.Bezout

/-! # The two candidate powers on a quartic cannot be affinely dependent -/

@[expose] public section
namespace J2.ThreeEightyNine.Quartic
open Check.Box

variable {K : Type*} [Field K] [CharP K 61] {e : Env K}

set_option maxRecDepth 4096

def mark (x y r : K) := r^2*(4*r^3+3*r^2+2*x*r+y)^3

def root (x y z r : K) := r^4+r^3+x*r^2+y*r+z = 0

omit [CharP K 61] in
theorem line_move (e : Env K) (a : K) (l : List ℕ) :
    Form.eval {e with z := a} (line l) = Form.eval e (line l) := by
  induction l with
  | nil => rfl
  | cons u us ih =>
    rw [line,Form.eval_add,Form.eval_mul,Form.eval_snd,ih,Form.eval_add,Form.eval_mul,
      Form.eval_snd,series_eval (e := {e with z := a}) (e' := e) rfl]

omit [CharP K 61] in
theorem value_eval (e : Env K) (a : K) (i j k l : List ℕ) :
    Form.eval {e with z := a} (value i j k l) =
      Form.eval e (line i)+a*(Form.eval e (line j)+a*(Form.eval e (line k)+
        a*Form.eval e (line l))) := by
  simp only [value,Form.eval_add,Form.eval_mul,Form.eval_third,line_move]

theorem reduced {x y z r s : K} (h : Zeroes (⟨x,y,z,0⟩ : Env K) equations)
    (hn : z ≠ 0) (hr : root x y z r) :
    let e : Env K := ⟨x,s,r,0⟩
    Form.eval e rel = 0 ∧ Form.eval e baseVal = mark x y r ∧
      Form.eval e squareVal = (mark x y r)^2 ∧
      Form.eval e directionVal = mark x y r*(r+s)^13 ∧
      Form.eval e doubledVal = (mark x y r*(r+s)^13)^2 := by
  intro e
  obtain ⟨ht,hb,hc⟩ := projection h hn
  have hx : Form.eval e rel = 0 := by
    rw [rel,Form.eval_sub,Form.eval_power,Form.eval_fst,
      series_eval (e := e) (e' := ⟨x,y,z,0⟩) rfl]
    simpa only [rel,Form.eval_sub,Form.eval_power,Form.eval_fst] using ht
  have hb' : Form.eval e second = y := (series_eval (e := e) (e' := ⟨x,y,z,0⟩) rfl 110 secondDigits).trans hb
  have hc' : Form.eval e third = z := (series_eval (e := e) (e' := ⟨x,y,z,0⟩) rfl 110 thirdDigits).trans hc
  have hf : Form.eval e quartic = 0 := by
    simp only [quartic,Form.eval_add,Form.eval_mul,Form.eval_power,Form.eval_third,
      Form.eval_fst,hb',hc']
    exact hr
  have hg : Form.eval e amplitude = mark x y r := by
    simp only [amplitude,Form.eval_add,Form.eval_mul,Form.eval_power,Form.eval_third,
      Form.eval_fst,hb']
    rw [Form.eval_ofNat e 4,Form.eval_ofNat e 3,Form.eval_ofNat e 2]
    norm_num [mark,e]
  have clean {f g u v : Form} {d : Size} {n : ℕ}
      (hw : Form.test d 61 n (f-g-u*quartic-v*rel) = true) : Form.eval e g = Form.eval e f := by
    have ht := Form.verified e (by decide : 0 < 61) (by decide) hw
    rw [Form.eval_sub,Form.eval_sub,Form.eval_sub,Form.eval_mul,Form.eval_mul,hf,hx,
      mul_zero,mul_zero,sub_zero,sub_zero,sub_eq_zero] at ht
    exact ht.symm
  have hr' := (clean base_reduction).trans hg
  have hd : Form.eval e directionVal = mark x y r*(r+s)^13 := by
    rw [clean direction_reduction,Form.eval_mul,hr',Form.eval_power,Form.eval_add,
      Form.eval_third,Form.eval_snd]
  refine ⟨hx,hr',?_,hd,?_⟩
  · rw [clean square_reduction,Form.eval_mul,hr',sq]
  rw [clean doubled_reduction,Form.eval_mul,hd,sq]

end J2.ThreeEightyNine.Quartic
