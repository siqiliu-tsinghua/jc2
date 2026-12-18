module

public import J2.Seven360.Double.Reading

/-! # Vanishing of the two tests supported on cubic orbits -/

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


open MomentOrder

variable {v : K} {y' : ℕ → K → ℕ → K}

structure Sampling (P Q : Plane K) (a : K) (f : K[X]) (n : ℕ) (y' : ℕ → K → ℕ → K) :
    Prop extends Spectrum P Q a where
  depth : 23 ≤ n
  ne : f ≠ 0
  orders : ∀ z : K, f.rootMultiplicity z = (border P).rootMultiplicity z
  reads : ∀ l ≤ 6, Readings P Q f n l 12 (y' l)

namespace Sampling
variable (h : Sampling P Q a f n y')

def test (a : K) := X^3*(X^3-C a)^2*(X^3-C (4*a))

include h

theorem at_first (g : K[X]) (h₀ : g.eval 0 = 0) (h₁ : ∀ z : K, z^3 = a → g.eval z = 0)
    (hz : z ∈ f.roots.toFinset) (hj : j ≤ 12) :
    (g.comp (X+C z)).coeff j * y' 5 z j = 0 := by
  have hk := (GD.root_mem h.ne).mp hz
  have hm := h.orders z
  have hh : f.rootMultiplicity z ≤ 10 := by
    by_cases he : z = 0
    · subst z;have := h.zero;omega
    have := h.others z he;omega
  by_cases hj' : j = 0
  · subst j
    simp only [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_C,zero_add]
    by_cases he : z = 0
    · rw [he,h₀,zero_mul]
    rcases h.others z he with hl|⟨hl,_⟩|⟨_,hl⟩
    · exact mul_eq_zero_of_right _ (read_weight (h.src.centered z) h.depth
        (by decide) hk (by omega) (h.reads 5 (by decide) z hz _ hj))
    · rw [h₁ _ hl,zero_mul]
    exact mul_eq_zero_of_right _ (read_weight (h.src.centered z) h.depth
      (by decide) hk (by omega) (h.reads 5 (by decide) z hz _ hj))
  rw [read_after h.src h.depth hz rfl hk hh h.reads hj (by omega),mul_zero]

theorem at_second (hz : z ∈ f.roots.toFinset) (hj : j ≤ 12) :
    ((test a).comp (X+C z)).coeff j * y' 6 z j = 0 := by
  have hk := (GD.root_mem h.ne).mp hz
  have hm := h.orders z
  have hs (hl : z^3 = 4*a ∨ z = 0) (he : f.rootMultiplicity z = 4) :
      ((test a).comp (X+C z)).coeff j * y' 6 z j = 0 := by
    by_cases hj' : j = 0
    · subst j
      rcases hl with hl|hl <;> simp [coeff_zero_eq_eval_zero,test,hl]
    rw [read_six_small h.src h.depth hz he h.reads hj (by omega),mul_zero]
  by_cases he : z = 0
  · subst z
    rcases h.zero with h₀|⟨h₀,hp⟩
    · exact hs (Or.inr rfl) (hm.trans h₀)
    by_cases hlt : j < 3
    · rw [map_zero,add_zero,comp_X,X_pow_dvd_iff.mp
        (show X^3 ∣ test a from dvd_mul_of_dvd_left (dvd_mul_right _ _) _) j hlt,zero_mul]
    have hv := h.reads 6 le_rfl _ hz _ hj
    rw [hm,h₀,show center (0:K) P = P by simp [center],
      show center (0:K) Q = Q by simp [center]] at hv
    exact mul_eq_zero_of_right _ (read_six_ten h.src h.depth hp (by omega) hv)
  rcases h.others z he with hl|⟨hl,hl'⟩|⟨hl,hl'⟩
  · exact mul_eq_zero_of_right _ (read_weight (h.src.centered z) h.depth le_rfl hk (by omega)
      (h.reads 6 le_rfl z hz _ hj))
  · by_cases hj' : 2 ≤ j
    · rw [read_six_eight h.src h.depth hz (hm.trans hl') h.reads hj hj',mul_zero]
    have hd : X^2 ∣ (test a).comp (X+C z) := by
      simp only [test,mul_comp,pow_comp]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr
        (by simp [coeff_zero_eq_eval_zero,hl])) _) _) _
    rw [X_pow_dvd_iff.mp hd _ (by omega),zero_mul]
  exact hs (Or.inl hl) (hm.trans hl')

theorem first (h₁ : 0 < j) (hj : j+3 ≤ 12) {u : K}
    (hv : Probe P (y K^j*Q) f 40 n 5 v) (hu : Probe P (y K^(j+3)*Q) f 40 n 5 u) :
    u = a*v := by
  let g := X^(j+3)+C (-a)*X^j
  have hg : g.natDegree ≤ 12 := (natDegree_add_le ..).trans (max_le
    (by rw [natDegree_X_pow];omega)
    ((natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow];omega)))
  have hh : Probe P (vertical g*Q) f 40 n 5 (u+-a*v) := by
    rw [show g = _ from rfl,map_add,map_mul,map_pow,map_pow,vertical_X,vertical_C,add_mul,mul_assoc]
    exact hu.add (hv.scale _)
  have h₀ : g.eval 0 = 0 := by simp [g,h₁.ne',zero_pow (by omega : j+3 ≠ 0)]
  have h₂ (z : K) (hz : z^3 = a) : g.eval z = 0 := by simp [g,pow_add,hz];ring
  have ht := (h.reads 5 (by decide)).sum (by decide) (by have := h.depth;omega) hh hg
  rw [Finset.sum_eq_zero (fun z hz => Finset.sum_eq_zero
    (fun p hp => h.at_first g h₀ h₂ hz (Nat.le_of_lt_succ (Finset.mem_range.mp hp))))] at ht
  linear_combination -ht

end Sampling

end Double

end J2.Seven360
