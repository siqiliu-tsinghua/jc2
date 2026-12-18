module

public import J2.Triple364.System

/-! # Kernel checking of polynomial left inverses over the quintic algebra -/

@[expose] public section
noncomputable section
namespace J2.Triple364
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H W : Plane K} {f R : Polynomial K}
    {e p n k a b i m j l r s c : ℕ} {J z u t B D L : K}
variable {g F G U₀ V₀ : K[X]} {a₀ b₀ c₀ d₀ v₀ : K}

open Check.Horner

def dot (B R : ℕ → List ℤ) : ℕ → List ℤ
  | 0 => []
  | k+1 => plus (dot B R k) (product (B k) (R k))

theorem dot_eval (t : K) (B R : ℕ → List ℤ) (k : ℕ) :
    val t (dot B R k) = ∑ n ∈ Finset.range k, val t (B n)*val t (R n) := by
  induction k with
  | zero => simp [dot,val]
  | succ k ih => rw [dot,val_plus,val_product,ih,Finset.sum_range_succ]

structure Inverse where
  scale : ℤ
  multipliers : ℕ → List ℤ
  corrections : ℕ → List ℤ

def compare (m i : ℕ) (C : Inverse) (j : ℕ) : List ℤ :=
  let A := dot C.multipliers (fun n => system m n j) 12
  plus (if j = i then [-C.scale] else []) (plus A (product modulus (C.corrections j)))

def test (m i : ℕ) (C : Inverse) : Bool :=
  C.scale != 0 && (List.range 12).all fun j =>
    !active m j || (compare m i C j).all fun z => z == 0

theorem val_zero {l : List ℤ} (h : l.all (fun z => z == 0) = true) (t : K) : val t l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    rw [val,h.1,Int.cast_zero,ih h.2,mul_zero,add_zero]

structure Layer (m : ℕ) (t : K) (v : ℕ → K) : Prop where
  root : val t modulus = 0
  off : ∀ j, active m j = false → v j = 0
  rows : ∀ n, applyRow (system m) t v n = 0

theorem Layer.checked [CharZero K] {v : ℕ → K} (h : Layer m t v)
    {C : Inverse} (hi : i < 12) (ht : test m i C = true) : v i = 0 := by
  rw [test,Bool.and_eq_true,bne_iff_ne,List.all_eq_true] at ht
  let A := fun j => dot C.multipliers (fun n => system m n j) 12
  have hs : (∑ j ∈ Finset.range 12, val t (A j)*v j) = 0 := by
    simp only [A,dot_eval,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro n _
    rw [← Finset.mul_sum,← applyRow,h.rows,mul_zero]
  have he (j : ℕ) (hj : j ∈ Finset.range 12) :
      val t (A j)*v j = if j = i then C.scale*v j else 0 := by
    cases ha : active m j with
    | false =>
      rw [h.off _ ha,mul_zero,mul_zero,ite_self]
    | true =>
      have hb := ht.2 j (List.mem_range.mpr (Finset.mem_range.mp hj))
      rw [ha,Bool.not_true,Bool.false_or] at hb
      have hc := val_zero hb t
      rw [compare,val_plus,val_plus,val_product,h.root,zero_mul,add_zero] at hc
      by_cases hh : j = i
      · rw [ite_eq_left hh,val,val,mul_zero,add_zero,Int.cast_neg,neg_add_eq_zero] at hc
        rw [ite_eq_left hh,show val t (A j) = C.scale from hc.symm]
      rw [ite_eq_right hh,val,zero_add] at hc
      rw [ite_eq_right hh,show val t (A j) = 0 from hc,zero_mul]
  rw [Finset.sum_congr rfl he] at hs
  simp only [Finset.sum_ite_eq',Finset.mem_range,hi,ite_true] at hs
  exact (mul_eq_zero.mp hs).resolve_left (Int.cast_ne_zero.mpr ht.1)

def Full (m : ℕ) : Prop := ∀ {K : Type*} [Field K] [CharZero K] {t : K} {v : ℕ → K},
  Layer m t v → ∀ i < 12, v i = 0

end J2.Triple364
