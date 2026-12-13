module

public import J2.OneSixtyFive.Quotients
public import J2.Check.Local
public import J2.Check.Labels

/-! # Coefficient equations for the first three layers

Read only the strip of width two above each Newton line. The parameter
and the four series may be rescaled before extracting the equations.
-/

@[expose] public section
open MvPolynomial
namespace J2.OneSixtyFive.Seven
open Check

def tag (s h i j : ℕ) := label (s+16*(5*i+2*j-h)+i)

def slots (s h : ℕ) : Check.Table := fun i j =>
  if h ≤ 5*i+2*j ∧ 5*i+2*j ≤ h+2 then (tag s h i j,1) else (0,0)

def pt := slots 0 42
def qt := slots 48 70
def atab := slots 96 26
def btab := slots 144 40

def convolution (p q : Check.Table) (c : ℤ) (i j : ℕ) : Row :=
  (List.range (i+1)).flatMap fun b =>
    (List.range (j+1)).flatMap fun a => pairRow (p b a) (q (i-b) (j-a)) c

def system : System := fun i j =>
  if 112 ≤ 5*i+2*j ∧ 5*i+2*j ≤ 114 ∧ ¬(22 = i ∧ 1 = j) then localRow 9 15 pt qt i j
  else if i < 6 ∧ 6 ≤ j ∧ 96 ≤ 5*i+2*j ∧ 5*i+2*j ≤ 98 then
    convolution pt pt 1 i (j-6) ++ convolution qt atab (-1) i j
  else if i < 9 ∧ 6 ≤ j ∧ 82 ≤ 5*i+2*j ∧ 5*i+2*j ≤ 84 then
    pairRow (qt i (j-6)) (1,1) 1 ++ convolution pt btab (-1) i j
  else []

variable {K : Type*} [Field K] {P Q A B : Plane K} {h k s t i j : ℕ}
    {σ : ℕ → K} {u v w J : K}

structure Strip (σ : ℕ → K) (P : Plane K) (s h : ℕ) (u v : K) : Prop where
  low : Bound (inward 2 5) P (-(h:ℤ))
  read : ∀ i j, h ≤ 5*i+2*j → 5*i+2*j ≤ h+2 →
    value σ (tag s h i j) = u*v^i*entry P i j

def get (σ : ℕ → K) (p : Check.Table) (i j : ℕ) :=
  ((p i j).2:K)*value σ (p i j).1

theorem Strip.zero (a : Strip σ P s h u v) (hl : 5*i+2*j < h) :
    entry P i j = 0 := by
  by_contra hn
  have hh := a.low _ (mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at hh
  omega

theorem Strip.slot (a : Strip σ P s h u v) (hl : 5*i+2*j ≤ h+2) :
    get σ (slots s h) i j = u*v^i*entry P i j := by
  by_cases hv : h ≤ 5*i+2*j
  · simp [get,slots,hv,hl,a.read i j hv hl]
  · simp [get,slots,hv,a.zero (lt_of_not_ge hv)]

theorem Strip.product (a : Strip σ P s h u v) (b : Strip σ Q t k w v)
    (hl : 5*i+2*j ≤ h+k+2) {l m : ℕ} (hi : l ≤ i) (hj : m ≤ j) :
    get σ (slots s h) l m * get σ (slots t k) (i-l) (j-m) =
      (u*w)*v^i*(entry P l m*entry Q (i-l) (j-m)) := by
  by_cases h₁ : 5*l+2*m ≤ h+2
  · rw [a.slot h₁]
    by_cases h₂ : 5*(i-l)+2*(j-m) ≤ k+2
    · rw [b.slot h₂]
      conv_rhs => rw [← Nat.add_sub_of_le hi,pow_add,Nat.add_sub_cancel_left]
      ring
    · rw [a.zero (by omega)]; ring
  · rw [b.slot (by omega),b.zero (by omega)]; ring

theorem Strip.mul (a : Strip σ P s h u v) (b : Strip σ Q t k w v)
    (hl : 5*i+2*j ≤ h+k+2) (c : ℤ) :
    rowValue σ (convolution (slots s h) (slots t k) c i j) =
      (c:K)*(u*w)*v^i*entry (P*Q) i j := by
  rw [entry_mul]
  simp only [convolution,row_range,row_pair,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl'
  apply Finset.sum_congr rfl
  intro m hm
  rw [mul_assoc,← get,← get,a.product b hl (Nat.le_of_lt_succ (Finset.mem_range.mp hl'))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]
  ring

theorem Strip.bracket (a : Strip σ P 0 42 u v) (b : Strip σ Q 48 70 w v)
    (hl : 5*i+2*j ≤ 114) :
    rowValue σ (localRow 9 15 pt qt i j) = (u*w)*v^i*entry (y K*localJac 9 15 P Q) i j := by
  have he : y K*localJac 9 15 P Q = radial 9 P*(X 1*pderiv 1 Q) -
      (X 1*pderiv 1 P)*radial 15 Q := by unfold localJac y; ring
  rw [he,entry_sub,entry_mul,entry_mul]
  simp only [localRow,pt,qt,row_range,row_pair,entry_euler,entry_radial,idx_right,
    ← Finset.sum_sub_distrib,Finset.mul_sum,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro l hl'
  apply Finset.sum_congr rfl
  intro m hm
  rw [mul_assoc,← get,← get,a.product b hl (Nat.le_of_lt_succ (Finset.mem_range.mp hl'))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]
  push_cast
  ring

theorem row_append (p q : Row) :
    rowValue σ (p++q) = rowValue σ p+rowValue σ q := by simp [rowValue]

theorem y_six {N : ℕ} (hd : x K^N ∣ y K^6*P-Q) (hi : i < N) (hj : 6 ≤ j) :
    entry P i (j-6) = entry Q i j := by
  have ht := x_dvd_entry hd hi j
  rw [entry_sub,sub_eq_zero] at ht
  rw [← ht,← slice_coeff,← slice_coeff,← Moment.slice_y P 6 (j-6),Nat.sub_add_cancel hj]

theorem as_solution {m n : ℕ} (hp : Strip σ P 0 42 (u^3) v) (hq : Strip σ Q 48 70 (u^5) v)
    (ha : Strip σ A 96 26 u v) (hb : Strip σ B 144 40 (u^2) v)
    (h : QuotientPair P Q A B m n) (he : localJac 9 15 P Q = C J*x K^22) :
    Solution σ system := by
  intro i j
  unfold system
  split
  · rename_i ht
    rw [hp.bracket hq ht.2.1,he,show y K*(C J*x K^22) = C J*(x K^22*y K^1) by ring,
      entry_monomial,ite_eq_right ht.2.2,mul_zero]
  split
  · rename_i ht
    rw [row_append,pt,qt,atab,hp.mul hp (by omega),hq.mul ha (by omega),← pow_two P,
      y_six h.divA ht.1 ht.2.1]
    push_cast
    ring
  split
  · rename_i ht
    rw [row_append,pt,btab,row_pair,← get,qt,hq.slot (by omega),hp.mul hb (by omega),
      y_six h.divB ht.1 ht.2.1]
    simp only [value_one]
    push_cast
    ring
  · rfl

theorem last (hp : Strip σ P 0 42 (u^3) v) (hq : Strip σ Q 48 70 (u^5) v)
    (he : localJac 9 15 P Q = C J*x K^22) (hn : J ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    value σ (tag 0 42 8 1) ≠ 0 := by
  have hh := hp.bracket hq (by decide : 5*22+2*1 ≤ 114)
  rw [he,show y K*(C J*x K^22) = C J*(x K^22*y K^1) by ring,entry_monomial,ite_eq_left ⟨rfl,rfl⟩] at hh
  rw [show localRow 9 15 pt qt 22 1 = [(tag 0 42 8 1,tag 48 70 14 0,-1)] from by decide +kernel] at hh
  intro hz
  simp [rowValue,hz,hu,hv,hn] at hh

end J2.OneSixtyFive.Seven
