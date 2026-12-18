module

public import J2.Seven360.Double.Varied

/-! # A recurrence for exactly cleared central moments -/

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


open Minors

def jump (i : ℕ) := pole (i+2)-pole i-1
def limit (i : ℕ) := 2*pole i+3-i

def central (F : K[X]) (c : K) (Y : ℕ → K[X]) (j : ℕ) : ℕ → K[X]
  | 0 => Y j
  | k+1 => central F c Y (j+2) k - C (c*F.eval 0)*F^jump (j+2*k) * central F c Y j k

variable {F : K[X]} {c : K} {Y : ℕ → K[X]} {u v : ℕ → K}

omit [CharZero K] [IsAlgClosed K] in
theorem central_bound (hf : F.natDegree = 2)
    (hm : ∀ i ≤ 12, (Y i).natDegree ≤ limit i) (hj : j+2*k ≤ 12) :
    (central F c Y j k).natDegree ≤ limit (j+2*k) := by
  induction k generalizing j with
  | zero => simpa [central] using hm j (by omega)
  | succ k ih =>
    rw [central,show j+2*(k+1) = j+2*k+2 by omega]
    refine (natDegree_sub_le ..).trans (max_le ?_ ?_)
    · rw [show j+2*k+2 = j+2+2*k by omega]
      exact ih (by omega)
    apply natDegree_mul_le.trans
    refine (Nat.add_le_add (natDegree_C_mul_le ..) (ih (by omega))).trans ?_
    rw [natDegree_pow,hf]
    unfold jump limit pole
    omega

omit [CharZero K] [IsAlgClosed K] in
theorem central_eq (hh : ∀ i ≤ 12, X^8 ∣ Y i-F^pole i*L' i) (hj : j+2*k ≤ 12) :
    X^8 ∣ central F c Y j k - F^(pole (j+2*k)-k)*varied F c L' j 0 k := by
  induction k generalizing j with
  | zero => simpa [central,varied,paired] using hh j (by omega)
  | succ k ih =>
    let p := j+2*k
    have h₁ := ih (j := j+2) (by omega)
    have h₂ := dvd_mul_of_dvd_right (ih (j := j) (by omega)) (C (c*F.eval 0)*F^jump p)
    have h₃ := dvd_sub h₁ h₂
    convert h₃ using 1
    rw [central,varied_step,show j+2*(k+1) = p+2 by unfold p;omega,
      show j+2+2*k = p+2 by unfold p;omega]
    have he : F^(pole (p+2)-k) = F^(pole (p+2)-(k+1))*F := by
      rw [← pow_succ]
      congr 1
      unfold p pole;omega
    have ht : F^jump p*F^(pole (j+2*k)-k) = F^(pole (p+2)-(k+1)) := by
      rw [← pow_add]
      congr 1
      unfold jump p pole;omega
    rw [he]
    change central F c Y (j+2) k-C (c*F.eval 0)*F^jump p*central F c Y j k - _ = _
    linear_combination -(C (c*F.eval 0)*varied F c L' j 0 k)*ht

omit [CharZero K] [IsAlgClosed K] in
theorem central_order (hh : ∀ i ≤ 12, X^8 ∣ Y i-F^pole i*L' i)
    (h : ∀ i p : ℕ, i+2*p ≤ 12 → p ≤ 6 →
      At (4+p/2) (paired c L' i p) (major z w u v i p)) (hj : j+2*k ≤ 12) :
    At (4+k/2) (central F c Y j k) (F.eval 0^pole (j+2*k)*major z w u v j k) := by
  have hs := varied_order (j := j) (k := k) (l := 0) F h (by omega) (by omega)
  rw [Nat.zero_add] at hs
  have ht := combine (index_zero (F^(pole (j+2*k)-k))) hs
  rw [Nat.zero_add,eval_pow,← mul_assoc,← pow_add,
    Nat.sub_add_cancel (by unfold pole;omega : k ≤ pole (j+2*k))] at ht
  exact ht.congr (central_eq hh hj) (by omega)

end Double

end J2.Seven360
