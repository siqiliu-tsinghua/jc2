module

public import J2.Check.Lanes.Mask
public import J2.GD.Jet.Agree

/-! # Packing polynomial rows and their Euler derivatives over arbitrary rings -/

@[expose] public section
noncomputable section
namespace J2.Check.Filtered
open Polynomial Packed

/-- The second component bounds all the coefficients in the first. -/
def Represents {R : Type*} [CommRing R] (w : Word) (f : R[X]) : Prop :=
  ∃ t : ℕ[X], t.eval base = w.1 ∧ t.eval 1 = w.2 ∧ t.map (Nat.castRingHom R) = f

variable {R : Type*} [CommRing R] {p n i j k b : ℕ} {f g : R[X]}

variable {w u : Word}

theorem literal (R : Type*) [CommRing R] (i : ℕ) : Represents (lit i) (i:R[X]) := by
  exact ⟨C i,eval_C,eval_C,by simp⟩

theorem indeterminate (R : Type*) [CommRing R] : Represents indet (X:R[X]) := by
  exact ⟨X,eval_X,eval_X,map_X _⟩

theorem Represents.add (h : Represents w f) (hg : Represents u g) :
    Represents (plus w u) (f+g) := by
  obtain ⟨a,ha,ha',rfl⟩ := h
  obtain ⟨b,hb,hb',rfl⟩ := hg
  exact ⟨a+b,by rw [Polynomial.eval_add,ha,hb]; rfl,by rw [Polynomial.eval_add,ha',hb']; rfl,
    Polynomial.map_add ..⟩

theorem Represents.mul (h : Represents w f) (hg : Represents u g) :
    Represents (prod w u) (f*g) := by
  obtain ⟨a,ha,ha',rfl⟩ := h
  obtain ⟨b,hb,hb',rfl⟩ := hg
  exact ⟨a*b,by rw [Polynomial.eval_mul,ha,hb]; rfl,by rw [Polynomial.eval_mul,ha',hb']; rfl,
    Polynomial.map_mul ..⟩

def unpack (R : Type*) [CommRing R] : ℕ → ℕ → R[X]
  | 0, _ => 0
  | n+1, b => if b < 64 then b else ↑(b%64)+X*unpack R n (b/64)

/-- Read a polynomial and optionally apply the operator `i + X d/dX`. -/
def read (euler : Bool) : ℕ → ℕ → ℕ → Word
  | 0, _, _ => lit 0
  | n+1, b, i =>
    let a := if euler then i else 1
    if b < 64 then lit (a*b)
    else plus (lit (a*(b%64))) (prod indet (read euler n (b/64) (i+1)))

theorem unpack_degree (R : Type*) [CommRing R] (n b : ℕ) :
    (unpack R (n+1) b).natDegree ≤ n := by
  induction n generalizing b with
  | zero =>
    rw [unpack]; split <;> simp [unpack]
  | succ n ih =>
    rw [unpack]; split
    · simp
    apply natDegree_add_le_of_degree_le
    · simp
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_X_le (ih _)).trans (by omega))

theorem read_ok (R : Type*) [CommRing R] (n b i : ℕ) :
    Represents (read false n b i) (unpack R n b) := by
  induction n generalizing b i with
  | zero => simpa [read,unpack] using literal R 0
  | succ n ih =>
    simp only [read,unpack,Bool.false_eq_true,ite_false,one_mul]
    split
    · exact literal R _
    exact (literal R _).add ((indeterminate R).mul (ih _ _))

def op (i : ℕ) (f : R[X]) := (i:R[X])*f+X*derivative f

theorem read_radial (R : Type*) [CommRing R] (n b i : ℕ) :
    Represents (read true n b i) (op i (unpack R n b)) := by
  induction n generalizing b i with
  | zero => simpa [op,read,unpack] using literal R 0
  | succ n ih =>
    simp only [read,unpack,ite_true]
    split
    · simpa [op] using literal R (i*b)
    have h := (literal R (i*(b%64))).add ((indeterminate R).mul (ih (b/64) (i+1)))
    convert h using 1
    simp only [op,map_add,derivative_mul,derivative_X,derivative_natCast,Nat.cast_mul,
      Nat.cast_succ]
    ring

end J2.Check.Filtered
