module

public import J2.Seven360.Double.Interpolate

/-! # Varying the center by a polynomial of positive order -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open Minors Hankel

variable {u v : ℕ → K} {c : K}

def paired (c : K) (m : ℕ → K[X]) (j : ℕ) : ℕ → K[X]
  | 0 => m j
  | k+1 => paired c m (j+2) k - C c * paired c m j k

def varied (F : K[X]) (c : K) (m : ℕ → K[X]) (j l : ℕ) : ℕ → K[X]
  | 0 => paired c m j l
  | k+1 => F * varied F c m j (l+1) k + C c*(F-C (F.eval 0)) * varied F c m j l k

omit [CharZero K] [IsAlgClosed K] in
theorem pairing (t : Minors.Table P Q T 40 n 6 L') (hj : j+2*l ≤ 12) :
    Read P (vertical (X^j*(X^2-C c)^l)*Q) T 40 n (paired c L' j l) := by
  induction l generalizing j with
  | zero => simpa [paired] using t j (by omega)
  | succ l ih =>
    have h := (ih (j := j+2) (by omega)).add ((ih (j := j) (by omega)).scale (-c))
    rw [paired,sub_eq_add_neg (paired c L' (j+2) l),← neg_mul,← map_neg]
    convert h using 2
    rw [pow_succ,pow_add]
    simp only [map_mul,map_sub,map_pow,vertical_C,vertical_X,map_neg]
    ring

omit [CharZero K] [IsAlgClosed K] in
theorem varied_step (F : K[X]) (c : K) (m : ℕ → K[X]) (j l k : ℕ) :
    varied F c m j l (k+1) =
      F*varied F c m (j+2) l k - C (c*F.eval 0)*varied F c m j l k := by
  induction k generalizing l with
  | zero =>
    simp only [varied,paired,map_mul]
    ring
  | succ k ih =>
    conv_lhs => rw [varied,ih,ih]
    conv_rhs => simp only [varied]
    ring

def major (z w : K) (u v : ℕ → K) (j l : ℕ) :=
  if 2 ∣ l then z^j*u (l/2)+w^j*v (l/2) else 0

omit [CharZero K] [IsAlgClosed K] in
theorem varied_order (F : K[X]) (h : ∀ i p : ℕ, i+2*p ≤ 12 → p ≤ 6 →
    At (4+p/2) (paired c L' i p) (major z w u v i p))
    (hj : j+2*(l+k) ≤ 12) (hl : l+k ≤ 6) :
    At (4+(l+k)/2) (varied F c L' j l k) (F.eval 0^k*major z w u v j (l+k)) := by
  induction k generalizing l with
  | zero => simp only [Nat.add_zero,varied,pow_zero,one_mul];exact h j l hj hl
  | succ k ih =>
    have hh := combine (index_zero F) (ih (l := l+1) (by omega) (by omega))
    rw [Nat.zero_add,show l+1+k = l+(k+1) by omega,← mul_assoc,← pow_succ'] at hh
    have hz : At (4+(l+(k+1))/2) (C c*(F-C (F.eval 0))*varied F c L' j l k) 0 := by
      have hd : X^1 ∣ C c*(F-C (F.eval 0)) := by
        rw [pow_one,X_dvd_iff,coeff_zero_eq_eval_zero];simp
      have hs := combine (spot hd) (ih (l := l) (by omega) (by omega))
      by_cases he : 2 ∣ l+k
      · exact hs.smaller (by omega)
      rwa [show 1+(4+(l+k)/2) = 4+(l+(k+1))/2 by omega,major,ite_eq_right he,mul_zero,mul_zero] at hs
    rw [varied]
    simpa only [add_zero] using hh.add hz

end Double

end J2.Seven360
