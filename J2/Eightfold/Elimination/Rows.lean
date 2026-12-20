module

public import J2.Check.ExactForm
public import J2.Eightfold.FourRows

/-! # Four linear conditions on the cubic, in certificate form -/

@[expose] public section

namespace J2.Eightfold.Pencil.Elimination

open Check.Exact

structure Vector where
  a : Form
  b : Form
  c : Form
  d : Form

def mass (r s : Form) : Vector :=
  let x := -s.power 2
  let y := r.power 2
  ⟨r+s+1, r*x+s*y, r*x.power 2+s*y.power 2, r*x.power 3+s*y.power 3⟩

def line (x y z i j k Y N : Form) : Vector :=
  ⟨Y, Y*x+N*(i+j+k), Y*x.power 2+N*(2*i*x+j*(x+y)+k*(x+z)),
    Y*x.power 3+N*(3*i*x.power 2+j*(x.power 2+x*y+y.power 2)+k*(x.power 2+x*z+z.power 2))⟩

def sc (r s q : Form) := 7*q*r.power 2*s.power 2
def L (r s q e : Form) := (7-e*r)*q*r.power 2 + 49*s*r.power 2*s.power 2
def R (r s q e : Form) := (e*s-7)*q*s.power 2 - 49*r*r.power 2*s.power 2
def T (r s q f : Form) := (f-7*r)*q*r.power 2 - (f-7*s)*q*s.power 2
def base (q : Form) := 7*(Form.fst.power 2+Form.third.power 2)-q
def delta (q e f : Form) :=
  let r := Form.fst
  let s := Form.third
  (r.power 2+s.power 2)*T r s q f-r.power 2*L r s q e-s.power 2*R r s q e

def row0 := mass .fst .third

def row1 (q e : Form) :=
  let r := Form.fst
  let s := Form.third
  line (-s.power 2) (r.power 2) 0 r s 1 (L r s q e) (sc r s q)

def row2 (q e : Form) :=
  let r := Form.fst
  let s := Form.third
  line (r.power 2) 0 (-s.power 2) s 1 r (R r s q e) (sc r s q)

def row3 (q f : Form) :=
  let r := Form.fst
  let s := Form.third
  line 0 (-s.power 2) (r.power 2) 1 r s (T r s q f) (sc r s q)

def col (q e f : Form) (m : Vector) (π : Vector → Form) :=
  m.a*π row0 + m.b*π (row1 q e) + m.c*π (row2 q e) + m.d*π (row3 q f)

variable {K : Type*} [Field K] {r l s a b c g : K}

@[simp] theorem num0 (r l s : K) : Form.eval r l s 0 = 0 := by
  change ((0 : ℤ) : K) = _
  norm_num

@[simp] theorem num1 (r l s : K) : Form.eval r l s 1 = 1 := by
  change ((1 : ℤ) : K) = _
  norm_num

@[simp] theorem num2 (r l s : K) : Form.eval r l s 2 = 2 := by
  change ((2 : ℤ) : K) = _
  norm_num

@[simp] theorem num3 (r l s : K) : Form.eval r l s 3 = 3 := by
  change ((3 : ℤ) : K) = _
  norm_num

@[simp] theorem num6 (r l s : K) : Form.eval r l s 6 = 6 := by
  change ((6 : ℤ) : K) = _
  norm_num

@[simp] theorem num7 (r l s : K) : Form.eval r l s 7 = 7 := by
  change ((7 : ℤ) : K) = _
  norm_num

@[simp] theorem num8 (r l s : K) : Form.eval r l s 8 = 8 := by
  change ((8 : ℤ) : K) = _
  norm_num

@[simp] theorem num49 (r l s : K) : Form.eval r l s 49 = 49 := by
  change ((49 : ℤ) : K) = _
  norm_num

noncomputable def value (r l s : K) (M : Vector) (a b c g : K) :=
  Form.eval r l s M.a*a + Form.eval r l s M.b*b + Form.eval r l s M.c*c + Form.eval r l s M.d*g

theorem value_line (x y z i j k Y N : Form) :
    value r l s (line x y z i j k Y N) a b c g =
      test (Form.eval r l s x) (Form.eval r l s y) (Form.eval r l s z)
        (Form.eval r l s i) (Form.eval r l s j) (Form.eval r l s k)
        (Form.eval r l s Y) (Form.eval r l s N) a b c g := by
  simp [value,line,test,cubic,slope,secant]
  ring

theorem eval_base (q : Form) (h : 7*(r^2+s^2) = Form.eval r l s q) :
    Form.eval r l s (base q) = 0 := by
  simp [base,h]

theorem eval_delta (q e f : Form)
    (h : (r^2+s^2)*centerY r s (Form.eval r l s q) (Form.eval r l s f) -
      r^2*leftY r s (Form.eval r l s q) (Form.eval r l s e) -
      s^2*rightY r s (Form.eval r l s q) (Form.eval r l s e) = 0) :
    Form.eval r l s (delta q e f) = 0 := by
  simpa [delta,L,R,T,leftY,rightY,centerY] using h

set_option maxHeartbeats 800000 in
theorem combine (q e f : Form) (m : Vector) {D : K}
    (h : FourRows r s (Form.eval r l s q) (Form.eval r l s e) (Form.eval r l s f) a b c g)
    (h0 : Form.eval r l s (col q e f m Vector.a) = 0)
    (h1 : Form.eval r l s (col q e f m Vector.b) = 0)
    (h2 : Form.eval r l s (col q e f m Vector.c) = 0)
    (h3 : Form.eval r l s (col q e f m Vector.d) = D) :
    D = 0 := by
  have hm : value r l s row0 a b c g = 0 := by
    simp [value,row0,mass]
    have hm := h.mass
    unfold cubic at hm
    linear_combination hm
  have hl : value r l s (row1 q e) a b c g = 0 := by
    simpa [row1,value_line,L,sc,leftY,scale] using h.left
  have hr : value r l s (row2 q e) a b c g = 0 := by
    simpa [row2,value_line,R,sc,rightY,scale] using h.right
  have ht : value r l s (row3 q f) a b c g = 0 := by
    simpa [row3,value_line,T,sc,centerY,scale] using h.center
  unfold value at hm hl hr ht
  simp only [col,Form.eval_plus,Form.eval_prod] at h0 h1 h2 h3
  apply (mul_eq_zero.mp (show D*g = 0 from ?_)).resolve_right h.top
  linear_combination Form.eval r l s m.a*hm + Form.eval r l s m.b*hl +
    Form.eval r l s m.c*hr + Form.eval r l s m.d*ht - a*h0 - b*h1 - c*h2 - g*h3

end J2.Eightfold.Pencil.Elimination
