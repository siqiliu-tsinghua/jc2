module

public import J2.DoubleFive.Window

/-! # Admissible coefficients from the two orders on the first nonzero row -/

@[expose] public section
noncomputable section
namespace J2.DoubleFive
open Polynomial Residue OneForty

variable {K : Type*} [Field K] {P R : Plane K} {a b d : K} {e i n : ℕ}

def Slot (e i n : ℕ) : Prop := i+2*n ≤ 4*e ∧ e-4*i/15+(e-i/3) ≤ n

instance (e i n : ℕ) : Decidable (Slot e i n) := by unfold Slot; infer_instance

theorem Window.slot (h : Window (x K^i*R) e 1 a b d) (hn : border R ≠ 0) :
    Slot e i (border R).natDegree := by
  have hw : (border R).rootMultiplicity 0 + (border R).rootMultiplicity 1 ≤ (border R).natDegree := by
    have hc := coprime_linear (v := (X-C (1:K))) (z := 0) (by simp)
    have ht := hc.pow.mul_dvd (pow_rootMultiplicity_dvd (border R) 0) (pow_rootMultiplicity_dvd (border R) 1)
    simpa only [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero (0:K)))
      (pow_ne_zero _ (X_sub_C_ne_zero (1:K))),natDegree_pow,natDegree_X_sub_C,mul_one] using
      natDegree_le_of_dvd ht hn
  have hit (T : Plane K) (m : ℕ) (hm : (border T).coeff m ≠ 0) :
      idx i m ∈ (x K^i*T).support := by
    rw [MvPolynomial.mem_support_iff,← entry]
    simpa only [zero_add] using show entry (x K^i*T) (0+i) m ≠ 0 by
      rw [entry_pad,entry,← border_coeff]
      exact hm
  have top := h.high _ (hit R _ (coeff_natDegree (p := border R) ▸ leadingCoeff_ne_zero.mpr hn))
  have hl := h.light
  have hh := h.heavy
  rw [map_mul,map_pow,subst_x] at hl
  rw [near,map_mul,map_pow,subst_x] at hh
  have he : border (subst (x K) (shiftY 3 d) R) = border R := by simp [shiftY,border_subst]
  have ht : border (near 1 a b R) = (border R).comp (X+C 1) := by simp [near,border_subst]
  have h₁ := hl _ (hit _ (border R).natTrailingDegree (by rw [he]; exact coeff_natTrailingDegree_ne_zero.mpr hn))
  have h₂ := hh _ (hit (near 1 a b R) ((border R).rootMultiplicity 1) (by
    rw [ht,rootMultiplicity_eq_natTrailingDegree]
    exact coeff_natTrailingDegree_ne_zero.mpr (comp_X_add_C_ne_zero_iff.mpr hn)))
  rw [wt_dir,idx_left,idx_right] at top
  rw [wt_inward,idx_left,idx_right] at h₁ h₂
  rw [row_order_zero] at hw
  unfold Slot
  refine ⟨by omega, (Nat.add_le_add ?_ ?_).trans hw⟩
  · rw [Nat.sub_le_iff_le_add,add_comm,← Nat.sub_le_iff_le_add,Nat.le_div_iff_mul_le (by decide)]
    omega
  · rw [Nat.sub_le_iff_le_add,add_comm,← Nat.sub_le_iff_le_add,Nat.le_div_iff_mul_le (by decide)]
    omega

/-- The quadratic common to the two expansions. Its constant of weight four
    stays in the free coefficients. -/
def quad (a b d : K) :=
  y K^2 - (1+MvPolynomial.C a*x K+MvPolynomial.C b*x K^2)*y K + MvPolynomial.C d*x K^3

def special (e i n : ℕ) := e = 6 ∧ i = 18 ∧ n = 2

instance (e i n : ℕ) : Decidable (special e i n) := by unfold special; infer_instance

def level (e i n : ℕ) := if special e i n then 0 else n/2

def mode (e i n : ℕ) :=
  if special e i n then 3
  else if n%2 = 0 then 0
  else if 4*i+15*(n/2)+12 < 15*e then 2 else 1

def topWeight : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | _ => 4

def lightOrder : ℕ → ℕ
  | 0 => 0
  | 1 => 12
  | 2 => 15
  | _ => 19

theorem Slot.allowed (h : Slot e i n) (he : e ≤ 6) :
    i+topWeight (mode e i n)+4*level e i n ≤ 4*e ∧
    4*i+lightOrder (mode e i n)+15*level e i n ≥ 15*e ∧
    i+3*level e i n ≥ 3*e := by
  have htest : ∀ E : Fin 7, ∀ I : Fin 25, ∀ N : Fin 13, Slot E.val I.val N.val →
      let e := E.val
      let i := I.val
      let n := N.val
      i+topWeight (mode e i n)+4*level e i n ≤ 4*e ∧
      4*i+lightOrder (mode e i n)+15*level e i n ≥ 15*e ∧
      i+3*level e i n ≥ 3*e := by decide +kernel
  have := h.1
  exact htest ⟨e,by omega⟩ ⟨i,by omega⟩ ⟨n,by omega⟩ h

end J2.DoubleFive
