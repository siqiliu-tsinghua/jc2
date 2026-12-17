module

public import J2.Mother26.Angle.Obstruction
public import J2.Mother26.Angle.Chain
public import J2.Check.Horner

/-! # Verifying a bivariate Bézout identity modulo 37

Each coefficient in x is a polynomial in t. Its natural-number lift is
packed using 512 bits per coefficient. The guard-bit check is performed
on the final sum, including the two multiples of the moduli. -/

@[expose] public section
namespace J2.Mother26.Angle

def clock : List ℤ :=
  [0,-64827,194481,-307503,371736,-383616,343809,-238176,109440,-30720,4096]

namespace Bi

def add : List Word → List Word → List Word
  | [],s => s
  | w::r,[] => w::r
  | w::r,v::s => plus w v::add r s

def mul : List Word → List Word → List Word
  | [],_ => []
  | w::r,s => add (s.map (times w)) ((0,0)::mul r s)

def row : List ℕ → Word
  | [] => (0,0)
  | n::s => plus (n,n) (times (radix 506,1) (row s))

def signed : ℤ → Word
  | .ofNat n => (n,n)
  | .negSucc n => (36*(n+1),36*(n+1))

structure Grid where
  rows : List Word

instance : NatCast Grid := ⟨fun i => ⟨[(i,i)]⟩⟩
instance : Add Grid := ⟨fun a b => ⟨add a.rows b.rows⟩⟩
instance : Mul Grid := ⟨fun a b => ⟨mul a.rows b.rows⟩⟩
instance : Sub Grid := ⟨fun a b => a + (↑(36:ℕ):Grid)*b⟩

def indet : Grid := ⟨[(0,0),(1,1)]⟩
def line (s : List ℕ) : Grid := ⟨[row s]⟩
def read (s : List (List ℕ)) : Grid := ⟨s.map row⟩
def curve (s : List ℤ) : Grid := ⟨s.map signed⟩

def check (g : Grid) : Bool := g.rows.all (fits 506 700)

variable {K : Type*} [Field K] {x t a b : K} {r s : List Word} {u v : Grid}

inductive Value (x t : K) : List Word → K → Prop
  | nil : Value x t [] 0
  | cons {w : Word} {s : List Word} {a b : K} (hp : Packed 506 w t a) (hs : Value x t s b) :
      Value x t (w::s) (a+x*b)

theorem lit (t : K) (n : ℕ) : Packed 506 (n,n) t n := ⟨Polynomial.C n,by simp⟩
theorem origin (t : K) : Packed 506 (0,0) t 0 := by simpa using lit t 0

theorem row_ok (t : K) (s : List ℕ) : Packed 506 (row s) t (poly t s) := by
  induction s with
  | nil => exact origin _
  | cons i s ih =>
    have ht : Packed 506 (radix 506,1) t t := ⟨Polynomial.X,by simp⟩
    exact (lit t i).plus (ht.times ih)

theorem Value.add (h : Value x t r a) (g : Value x t s b) :
    Value x t (Bi.add r s) (a+b) := by
  induction h generalizing s b with
  | nil => simpa [Bi.add] using g
  | cons hp hs ih =>
    cases g with
    | nil => rw [add_zero,Bi.add]; exact .cons hp hs
    | cons hq hr =>
      rw [Bi.add,add_add_add_comm,← mul_add]
      exact .cons (hp.plus hq) (ih hr)

theorem Value.scale {w : Word} (h : Packed 506 w t a) (g : Value x t s b) :
    Value x t (s.map (times w)) (a*b) := by
  induction g with
  | nil => rw [mul_zero]; exact .nil
  | cons hp _ ih =>
    rw [List.map_cons,mul_add,mul_left_comm a x]
    exact .cons (h.times hp) ih

theorem Value.mul (h : Value x t r a) (g : Value x t s b) :
    Value x t (Bi.mul r s) (a*b) := by
  induction h with
  | nil => rw [zero_mul]; exact .nil
  | cons hp _ ih =>
    rw [Bi.mul,add_mul,mul_assoc]
    simpa only [zero_add] using (Value.scale hp g).add (.cons (origin t) ih)

def Reads (x t : K) (g : Grid) (a : K) := Value x t g.rows a

theorem line_ok (x t : K) (l : List ℕ) : Reads x t (line l) (poly t l) := by
  simpa [Reads,line] using Value.cons (row_ok t l) (Value.nil (x := x))

theorem read_ok (x t : K) (l : List (List ℕ)) : ∃ a, Reads x t (read l) a := by
  induction l with
  | nil => exact ⟨_,.nil⟩
  | cons i l ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨_,Value.cons (row_ok t i) ha⟩

theorem indet_ok (x t : K) : Reads x t indet x := by
  simpa [Reads,indet] using
    Value.cons (origin t) (Value.cons (lit t 1) (Value.nil (x := x)))

theorem cast_ok (x t : K) (n : ℕ) : Reads x t n n := by
  change Value x t [(n,n)] (n:K)
  simpa using Value.cons (lit t n) (Value.nil (x := x))

theorem Reads.mul (h : Reads x t u a) (g : Reads x t v b) : Reads x t (u*v) (a*b) :=
  Value.mul h g

theorem Reads.add (h : Reads x t u a) (g : Reads x t v b) : Reads x t (u+v) (a+b) :=
  Value.add h g

variable [CharP K 37]

theorem compatible (x t : K) : Compatible (Reads x t) := by
  refine ⟨cast_ok x t,Reads.add,?_,Reads.mul⟩
  intro u v a b h g
  have he := h.add ((cast_ok x t 36).mul g)
  rw [neg_one K,neg_one_mul,← sub_eq_add_neg] at he
  exact he

theorem curve_ok (x t : K) (l : List ℤ) : Reads x t (curve l) (Check.Horner.val x l) := by
  induction l with
  | nil => exact Value.nil
  | cons i l ih =>
    have he : Packed 506 (signed i) t (i:K) := by
      cases i with
      | ofNat i => simpa [signed] using lit t i
      | negSucc i =>
        have hv := lit t (36*(i+1))
        rw [Nat.cast_mul,neg_one K] at hv
        simpa [signed] using hv
    exact Value.cons he ih

theorem Reads.zero (h : Reads x t u a) (hc : check u = true) : a = 0 := by
  obtain ⟨r⟩ := u
  change r.all (fits 506 700) = true at hc
  change Value x t r a at h
  induction h with
  | nil => rfl
  | cons hp _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at hc
    rw [hp.zero hc.1,ih hc.2,mul_zero,zero_add]

end Bi
end J2.Mother26.Angle
