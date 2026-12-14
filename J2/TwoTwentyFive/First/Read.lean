module

public import J2.TwoTwentyFive.First.Sheet

/-! # Reading the two positive layers of the ninth root and the physical source -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFive.Full
open Fold MvPolynomial

variable {K : Type*} [Field K] {P Q R : Plane K} {J z : K} {n m k : ℕ}

def piece (z : K) (r : ℕ) (P : Plane K) := scale (z^r)⁻¹ 1 1 (read (height r) P)

theorem piece_zero (hz : z ≠ 0)
    (h : border P = Polynomial.X^(height n)*(Polynomial.X+Polynomial.C z)^n) :
    piece z n P 0 0 = 1 := by
  have hh : At (height n) 0 0 0 (height n) := by unfold At; omega
  simp [piece,scale,hh.read_eq,base h,hz]

theorem support (hl : Level (dir 1 1) P (height n+n)) (h : piece z n P k m ≠ 0) :
    k ≤ n ∧ m ≤ 6*k ∧ 5*k ≤ height n+m := by
  have ht : read (height n) P k m ≠ 0 := by intro he; simp [piece,scale,he] at h
  have h₁ := of_read ht
  have h₂ : k ≤ n := le_of_not_gt (fun hi => ht (off hl hi))
  unfold At at h₁
  omega

theorem source_top (h : Frame P Q z J) : read 20 P 4 0 ≠ 0 := by
  intro hn
  have ht : At (4*5+4*9) 11 0 66 1 := by constructor <;> decide
  have he := ht.jac (r := 5) (s := 9) h.low h.high
  have hu : Fold.row (read 20 P) (read 36 Q) (coeffs (jacWeight 5 9)) 11 0 = 0 := by
    simp only [Fold.row,Nat.zero_add,Finset.sum_range_one,Nat.sub_zero]
    apply Finset.sum_eq_zero
    intro i _
    by_contra hh
    have h₁ := right_ne_zero_of_mul (left_ne_zero_of_mul hh)
    have h₂ := right_ne_zero_of_mul hh
    have h₃ := of_read h₁
    have h₄ := of_read h₂
    unfold At at h₃ h₄
    exact h₁ (by rwa [show i = 4 by omega])
  change Fold.row (read 20 P) (read 36 Q) _ 11 0 = entry (y K*localJac 25 45 P Q) 66 1 at he
  rw [hu,h.source,show y K*(C J*x K^66) = C J*(x K^66*y K^1) by ring,entry_monomial,
    ite_eq_left (by decide)] at he
  exact h.jn he.symm

variable [CharZero K] [IsAlgClosed K]

theorem Frame.actual (h : Frame P Q z J) : ∃ T : Board K, Actual T := by
  obtain ⟨U,V,H,hu,hv⟩ := h.normalize
  obtain ⟨S,hS,h₁,l₁,d₁⟩ := H.lift (n := 1) (by decide) (by decide)
  obtain ⟨R,hR,h₂,l₂,d₂⟩ := H.lift (n := 2) (by decide) (by decide)
  have hn : border V ≠ 0 := (Approx.origin_start H.q H.zn).ne
  refine ⟨make (piece z 5 U) (piece z 9 V) (piece z 1 S) (piece z 2 R),
    ⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro r k m _ ht
    rw [cell_spec]
    unfold make at ht
    split at ht
    · have := support h₁ ht
      exact ⟨.inl rfl,this.1,this.2.1,this.2.2,by simp,by simp⟩
    · have := support h₂ ht
      exact ⟨.inr (.inl rfl),this.1,this.2.1,this.2.2,by simp,by simp⟩
    · have hh := support H.left ht
      have hc : ¬(k = 5 ∧ m = 5) := by
        rintro ⟨rfl,rfl⟩
        apply ht
        have he : At (height 5) 5 5 25 0 := by constructor <;> decide
        simp only [piece,scale,he.read_eq,hu,zero_mul]
      omega
    · have hh := support H.right ht
      have hc : ¬(k = 4 ∧ m = 4) := by
        rintro ⟨rfl,rfl⟩
        apply ht
        have he : At (height 9) 4 4 20 20 := by constructor <;> decide
        simp only [piece,scale,he.read_eq,hv,zero_mul]
      omega
    · exact absurd rfl ht
  · intro k m _ hu
    simp only [make,piece,scaled]
    exact mul_eq_zero.mpr (.inl (jac_zero (k := k) (m := m) (r := 5) (s := 9) (N := 66)
      H.low H.high H.source (by unfold At; omega)))
  · intro n hn' k m _ ht
    rcases hn' with rfl|rfl <;> simp only [make,piece,scaled]
    · exact mul_eq_zero.mpr (.inl (log_zero (s := 9) (n := 1) l₁ H.high hn d₁ ht))
    · exact mul_eq_zero.mpr (.inl (log_zero (s := 9) (n := 2) l₂ H.high hn d₂ ht))
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact piece_zero (n := 1) H.zn hS
    · exact piece_zero (n := 2) H.zn hR
    · exact piece_zero (n := 5) H.zn H.p
    · exact piece_zero (n := 9) H.zn H.q
  · change piece z 5 U 4 0 ≠ 0
    simpa [piece,scale,height,H.zn] using source_top H
  · change piece z 5 U 1 6 ≠ 0
    simpa [piece,scale,height,H.zn] using H.sixth

end J2.TwoTwentyFive.Full
