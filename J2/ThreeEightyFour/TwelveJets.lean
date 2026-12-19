module

public import J2.Check.ExactForm

/-! # The two degree-six Taylor expansions and three Hermite conditions -/

@[expose] public section
namespace J2.ThreeEightyFour.Twelve.Jet
open Check.Exact

def two (t b : Form) := b-t*t
def three (a t b c : Form) := 2*a*c-2*t*two t b
def four (a t b c : Form) := -2*t*three a t b c-two t b*two t b
def five (a t b c : Form) := -2*t*four a t b c-2*two t b*three a t b c
def six (a t b c : Form) :=
  -2*t*five a t b c-2*two t b*four a t b c-three a t b c*three a t b c

def scaled (a t b c : Form) : ℕ → Form
  | 0 => (2*a).power 5*a
  | 1 => (2*a).power 5*t
  | 2 => (2*a).power 4*two t b
  | 3 => (2*a).power 3*three a t b c
  | 4 => (2*a).power 2*four a t b c
  | 5 => (2*a)*five a t b c
  | 6 => six a t b c
  | _ => 0

def quadratic := 3*(Form.third.power 2-1)-4*Form.fst-2*Form.third*Form.snd
def cubic := 2*(1-Form.third.power 2)+2*Form.fst+2*Form.third*Form.snd

def left (i : ℕ) := Form.third.power 5*scaled 1 Form.fst quadratic cubic i
def right (i : ℕ) :=
  scaled Form.third Form.snd (quadratic+3*cubic) cubic i

def eq0 :=
   462*left 0+252*left 1+126*left 2+56*left 3+21*left 4+6*left 5+left 6
  -462*right 0+210*right 1-84*right 2+28*right 3-7*right 4+right 5

def eq1 :=
  -462*left 0-210*left 1-84*left 2-28*left 3-7*left 4-left 5
  +462*right 0-252*right 1+126*right 2-56*right 3+21*right 4-6*right 5+right 6

def eq2 :=
   252*left 0+126*left 1+56*left 2+21*left 3+6*left 4+left 5
  -252*right 0+126*right 1-56*right 2+21*right 3-6*right 4+right 5

end J2.ThreeEightyFour.Twelve.Jet
