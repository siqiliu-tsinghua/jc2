module

public import J2.ThreeNinetyOne.Eleven.CubicCorrection

/-! # The next two linear equations in the central case -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing DoubleMinus
namespace DoublePlus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r s w : K[X]} {b c d e p q t : K} {n i j k m : ℕ}
  {F G H R S W : Polynomial (ResidueField O)} {a y z E P Q : ResidueField O}


variable [CharZero K]

theorem Basis.removed (x : Basis O t p q E 0 0) (hE : E ≠ 0)
    (hi : 21 ≤ 2*i+3*j) : Red O ((7:K)⁻¹*(p^i*q^j)) 0 := by
  have hh := ((((x.seven_div hE).mul (x.small.pow (2*i+3*j-21))).mul
    (x.left.pow i)).mul (x.right.pow j))
  have ht := x.nz
  rw [mul_assoc (7:K)⁻¹,← pow_add,Nat.add_sub_of_le hi,pow_add,pow_mul,pow_mul] at hh
  have hz : E⁻¹*0^(2*i+3*j-21)*0^i*0^j = 0 := by
    by_cases h : i = 0
    · rw [zero_pow (by omega : j ≠ 0),mul_zero]
    rw [zero_pow h,mul_zero,zero_mul]
  rw [hz] at hh
  convert hh using 1
  simp only [mul_pow,inv_pow]
  field_simp

omit [CharZero K] in
theorem vanish_power {k j : ℕ} (hp : Red O p 0) (hq : Red O q 0)
    (hk : 1 ≤ k+j) : Red O (p^k*q^j) 0 := by
  have hv := (hp.pow k).mul (hq.pow j)
  by_cases h : k = 0
  · rwa [zero_pow (by omega : j ≠ 0),mul_zero] at hv
  rwa [zero_pow h,zero_mul] at hv


theorem Basis.discard (x : Basis O t p q E 0 0) (hE : E ≠ 0)
    (hp : Red O p 0) (hq : Red O q 0) (hu : 1 ≤ k+j) (hv : Red O (d*e) a)
    (hn : 2*k+3*j < 21 → 7 ∣ n) :
    Red O (d*(7:K)⁻¹*((n:K)*(e*(p^k*q^j)))) 0 := by
  have ha : Red O ((7:K)⁻¹*((n:K)*(p^k*q^j))) 0 := by
    by_cases hl : 2*k+3*j < 21
    · obtain ⟨m,rfl⟩ := hn hl
      rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc (7:K),inv_mul_cancel_left₀ (by norm_num)]
      simpa only [mul_zero] using (Red.nat O m).mul (vanish_power hp hq hu)
    rw [mul_left_comm]
    simpa only [mul_zero] using (Red.nat O n).mul (x.removed hE (by omega : 21 ≤ 2*k+3*j))
  have hx := hv.mul ha
  rw [mul_zero] at hx
  convert hx using 1
  ring

theorem Basis.discard_tail (x : Basis O t p q E 0 0) (hE : E ≠ 0)
    (hp : Red O p 0) (hq : Red O q 0) (hi : 23 ≤ i) (hi' : i ≤ 48)
    (hP : Red O (d*p) P) (hQ : Red O (d*q) Q) (ht : 3 < size (k,j)) :
    Red O (d*(7:K)⁻¹*((entry 481 i (k,j):K)*p^k*q^j)) 0 := by
  change 3 < 2*k+3*j at ht
  have hh (a : ℕ × ℕ) (ha : size a ≤ 22) :=
    low_orders i (Finset.mem_Icc.mpr ⟨hi,hi'⟩) a ((mem_triangle a).mpr ha)
  cases k with
  | succ k =>
    rw [mul_assoc (entry 481 i _:K),pow_succ',mul_assoc p]
    apply x.discard hE hp hq (by omega) hP
    exact fun hn => hh _ (by unfold size; omega)
  | zero =>
    obtain _|j := j
    · omega
    rw [mul_assoc (entry 481 i _:K),pow_succ' q,mul_left_comm (p^0)]
    apply x.discard hE hp hq (by omega) hQ
    exact fun hn => hh _ (by unfold size; omega)

def secondConstant (i : ℕ) := entry 481 i (0,0)/49 % 7
def secondLeft (i : ℕ) := entry 481 i (1,0)/7 % 7
def secondRight (i : ℕ) := entry 481 i (0,1)/7 % 7

theorem next_numbers :
    (∀ i ∈ Finset.Icc 47 48, 49 ∣ entry 481 i (0,0)) ∧
    secondConstant 47 = 1 ∧ secondLeft 47 = 3 ∧ secondRight 47 = 5 ∧
    secondConstant 48 = 4 ∧ secondLeft 48 = 4 ∧ secondRight 48 = 5 := by
  decide +kernel

omit [CharZero K] in
theorem isolate_triangle {s : Finset (ℕ × ℕ)} {u : ℕ × ℕ → K}
    (hs : triangle 3 ⊆ s)
    (hz : ∀ a ∈ s, 3 < size a → Red O (u a) 0)
    (h₀ : Red O (u (0,0)) a) (h₁ : Red O (u (1,0)) y) (h₂ : Red O (u (0,1)) z) :
    Red O (∑ k ∈ s, u k) (a+y+z) := by
  have he : triangle 3 = {(0,0),(1,0),(0,1)} := by decide
  have hr : Red O (∑ k ∈ s \ triangle 3, u k) 0 := by
    refine red_sum_zero fun k hk => hz k (Finset.mem_sdiff.mp hk).1 ?_
    exact lt_of_not_ge fun hn => (Finset.mem_sdiff.mp hk).2 ((mem_triangle _).mpr hn)
  rw [← Finset.sum_sdiff hs,he,Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_singleton]
  rw [he] at hr
  simpa only [zero_add,add_assoc] using hr.add (h₀.add (h₁.add h₂))

variable [CharP (ResidueField O) 7]

theorem seven_drop (hn : 7 ∣ n) (hp : Red O (d*p) P) :
    Red O (d*(7:K)⁻¹*((n:K)*p)) (((n/7%7:ℕ):ResidueField O)*P) := by
  have he := congrArg (Nat.cast : ℕ → K) (Nat.mul_div_cancel' hn)
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  convert (red_mod O (n/7)).mul hp using 1
  rw [← he]
  field_simp

theorem Basis.next_row (x : Basis O t p q E 0 0) (hE : E ≠ 0)
    (hp : Red O p 0) (hq : Red O q 0) (hi : 47 ≤ i) (hi' : i ≤ 48)
    (hd : Red O (d*7) a) (hP : Red O (d*p) P) (hQ : Red O (d*q) Q) :
    Red O (d*(7:K)⁻¹*(cubic p q^481).coeff i)
      (secondConstant i*a+secondLeft i*P+secondRight i*Q) := by
  have hh (a : ℕ × ℕ) (ha : size a ≤ 22) :=
    low_orders i (Finset.mem_Icc.mpr ⟨by omega,hi'⟩) a ((mem_triangle a).mpr ha)
  rw [cubic_coeff p q (by omega),Finset.mul_sum]
  apply isolate_triangle
  · intro b hb
    rw [mem_triangle] at hb ⊢
    omega
  · exact fun ⟨_,_⟩ _ hn => x.discard_tail hE hp hq (by omega) hi' hP hQ hn
  · have he := congrArg (Nat.cast : ℕ → K) (Nat.mul_div_cancel'
      (next_numbers.1 i (Finset.mem_Icc.mpr ⟨hi,hi'⟩)))
    rw [Nat.cast_mul,Nat.cast_ofNat] at he
    unfold secondConstant
    convert (red_mod O (entry 481 i (0,0)/49)).mul hd using 1
    rw [← he]
    simp only [pow_zero,mul_one]
    field_simp
    ring
  · simpa only [pow_one,pow_zero,mul_one,secondLeft] using seven_drop (hh (1,0) (by decide)) hP
  · simpa only [pow_one,pow_zero,mul_one,secondRight] using seven_drop (hh (0,1) (by decide)) hQ

end DoublePlus

end J2.ThreeNinetyOne.Eleven
