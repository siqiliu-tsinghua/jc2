module

public import J2.GD.Positive.Theta

/-! # The three angular coefficients as a linear system over the base ring -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.AtEleven

abbrev Seq (R : Type*) := ℕ → R

structure Params (R : Type*) where
  main : Seq R
  u : R
  v : R
  s : R

structure Four (R : Type*) where
  a : Seq R
  b : Seq R
  c : Seq R
  d : Seq R

variable {R : Type*} [CommRing R]

def step (r i : ℕ) : R := 8*(r:R)-3*(i:R)

def upper (r i : ℕ) (f : Seq R) (p : Params R) : R :=
  ∑ j ∈ Finset.range 14,
    (13*(r:R)-5*(i:R)-(5+(r:R))*j)*f (i+j)*p.main j

def high (f : Seq R) (p : Params R) (i : ℕ) : R :=
  ∑ j ∈ Finset.range 14, if i ≤ j then
    (39+5*(i:R)-8*(j:R))*f (j-i)*p.main j else 0

def rowTwo (r : ℕ) (f : Seq R) (p : Params R) (i : ℕ) : R :=
  let o : R := step r i
  5*(o+1)*o*f i*p.s + upper r i f p

def rowThree (r : ℕ) (f : Seq R) (p : Params R) (i : ℕ) : R :=
  let o : R := step r i
  5*((11*(r:R)+4-4*(i:R))*(if i = 0 then 0 else f (i-1))*p.u+
      (10*(r:R)-4*(i:R))*f i*p.v)+
    12*(o+2)*rowTwo r f p i-40*(o+2)*(o+1)*o*f i*p.s

def series (r : ℕ) (f : Seq R) (p : Params R) : Four R :=
  ⟨f,fun i => step r i*f i,rowTwo r f p,rowThree r f p⟩

def conv (f g : Seq R) (i : ℕ) : R :=
  ∑ j ∈ Finset.range (i+1), f j*g (i-j)

/-- Products in the first four rows, with row weights 1,1,10,120. -/
def times (s : R) (p q : Four R) : Four R where
  a := conv p.a q.a
  b := fun i => conv p.a q.b i+conv p.b q.a i
  c := fun i => conv p.a q.c i+10*s*conv p.b q.b i+conv p.c q.a i
  d := fun i => conv p.a q.d i+12*conv p.b q.c i+12*conv p.c q.b i+conv p.d q.a i

def divide (f g : Seq R) : ℕ → Seq R
  | 0 => fun _ => 0
  | n+1 => fun i => g i - ∑ j ∈ Finset.range i, f (i-j)*divide f g n j

def solve (f g : Seq R) : Seq R := fun i => divide f g (i+1) i

def quotient (s : R) (p q : Four R) : Four R :=
  let a := solve p.a q.a
  let b := solve p.a (fun i => q.b i-conv p.b a i)
  let c := solve p.a (fun i => q.c i-10*s*conv p.b b i-conv p.c a i)
  let d := solve p.a (fun i => q.d i-12*conv p.b c i-12*conv p.c b i-conv p.d a i)
  ⟨a,b,c,d⟩

def read (f g : Seq R) (p : Params R) : R × R × R :=
  let a := series 3 f p
  let b := series 4 g p
  let c := quotient p.s a b
  let d := quotient p.s b (times p.s a a)
  (c.c 4,c.d 4,d.d 7)

structure Conditions (f : Seq R) (p : Params R) : Prop where
  above : ∀ i, 0 < i → i ≤ 12 → high f p i = 0
  two : rowTwo 3 f p 0 = 1920*p.s
  three : rowThree 3 f p 0 = 61440*p.s

def System (f g : Seq R) (p : Params R) : Prop :=
  Conditions f p ∧ read f g p = (0,0,0)

end J2.TwoForty.AtEleven
