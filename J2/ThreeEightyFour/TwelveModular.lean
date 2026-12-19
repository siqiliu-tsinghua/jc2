module

public import J2.ThreeEightyFour.TwelveRemainder
public import J2.ThreeEightyFour.TwelveCertify

/-! # Checking the remainder computations at the projected coordinates -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve.Trio
open Polynomial Check.Box

variable {K : Type*} [Field K] {A L M B R T : K[X]} {a b c d u v w x y z : K}

variable {s : Size} {n : ℕ} {e : Env K}

def values (e : Env K) (p : Trio Form) : Trio K :=
  ⟨Form.eval e p.lo,Form.eval e p.mid,Form.eval e p.hi⟩

theorem val_plus (e : Env K) (p q : Trio Form) :
    values e (p.plus q) = (values e p).plus (values e q) := rfl

theorem val_minus (e : Env K) (p q : Trio Form) :
    values e (p.minus q) = (values e p).minus (values e q) := by
  simp only [values,minus,Form.eval_sub]

theorem val_prod (e : Env K) (a b d : Form) (p q : Trio Form) :
    values e (prod a b d p q) = prod (Form.eval e a) (Form.eval e b) (Form.eval e d)
      (values e p) (values e q) := by
  simp only [values,prod,Form.eval_add,Form.eval_mul,Form.eval_sub]

theorem val_scale (e : Env K) (u : Form) (p : Trio Form) :
    values e (p.scale u) = (values e p).scale (Form.eval e u) := rfl

theorem val_det (e : Env K) (p q r : Trio Form) :
    Form.eval e (det p q r) = det (values e p) (values e q) (values e r) := by
  simp only [values,det,Form.eval_add,Form.eval_mul,Form.eval_sub]

theorem val_first (e : Env K) (a b : Form) :
    values e (first a b) = first (Form.eval e a) (Form.eval e b) := by
  simp [values,first]

theorem val_second (e : Env K) (a : Form) :
    values e (second a) = second (Form.eval e a) := by
  simp [values,second]
  rw [Form.eval_ofNat]
  norm_num

theorem val_delta (e : Env K) (v : Form) :
    values e (delta v) = delta (Form.eval e v) := by simp [values,delta]

theorem val_indet (e : Env K) :
    values e indet = indet := by simp [values,indet]

theorem val_slope (e : Env K) (p : Trio Form) :
    values e p.slope = (values e p).slope := by simp [values,slope]

def scalarTest (s : Size) (n : ℕ) (g f h u : Form) :=
  Form.test s 31 n (f-h-g*u)

def tripleTest (s : Size) (n : ℕ) (g : Form) (f h u : Trio Form) :=
  scalarTest s n g f.lo h.lo u.lo && scalarTest s n g f.mid h.mid u.mid &&
    scalarTest s n g f.hi h.hi u.hi

variable [CharP K 31] {g : Form}

theorem checked {f h u : Form} (hg : Form.eval e g = 0)
    (ht : scalarTest s n g f h u = true) :
    Form.eval e f = Form.eval e h := by
  have he := Form.verified e (s := s) (p := 31) (n := n) (by decide) (by decide) ht
  rwa [Form.eval_sub,Form.eval_sub,Form.eval_mul,hg,zero_mul,sub_zero,sub_eq_zero] at he

theorem triple {f h u : Trio Form} (hg : Form.eval e g = 0)
    (ht : tripleTest s n g f h u = true) :
    values e f = values e h := by
  simp only [tripleTest,Bool.and_eq_true] at ht
  rw [values,values,checked hg ht.1.1,checked hg ht.1.2,checked hg ht.2]

end J2.ThreeEightyFour.Twelve.Trio
