module

public import J2.Eight351.Packed
public import J2.OneFifty.Endgame
public import J2.TripleClock.Base

/-! # Polynomials represented by coefficient expressions -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Cert
open Eightfold.Mother TripleClock

variable {K : Type*} [Field K] {σ : ℕ → K}
  {M R F G : K[X]} {z w d : K} {m n j k : ℕ}

def poly (σ : ℕ → K) (m : ℕ) (f : ℕ → Form) : K[X] :=
  ∑ i ∈ Finset.range m, C (Form.eval σ (f i))*X^i

def sample (m : ℕ) (f : ℕ → Form) (z : Form) : Form :=
  Form.total (fun i => f i*z.power i) m

def slope (m : ℕ) (f : ℕ → Form) (z : Form) : Form :=
  Form.total (fun i => f i*Form.num i*z.power (i-1)) m

theorem sample_ok (f : ℕ → Form) (z : Form) :
    Form.eval σ (sample m f z) = (poly σ m f).eval (Form.eval σ z) := by
  simp [poly,sample,eval_finsetSum]

theorem slope_ok (f : ℕ → Form) (z : Form) :
    Form.eval σ (slope m f z) = (derivative (poly σ m f)).eval (Form.eval σ z) := by
  simp [poly,slope,derivative_mul,derivative_pow,eval_finsetSum,mul_assoc]

theorem degree (hm : 0 < m) (f : ℕ → Form) : (poly σ m f).natDegree < m := by
  unfold poly
  apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := m-1) _ _ ?_) (by omega)
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (by rw [Finset.mem_range] at hi; omega)

theorem recover (h : M.natDegree < m) {f : ℕ → Form}
    (he : ∀ i < m, Form.eval σ (f i) = M.coeff i) : poly σ m f = M := by
  rw [poly]
  exact (Finset.sum_congr rfl (fun i hi => by rw [he i (Finset.mem_range.mp hi)])).trans
    (M.as_sum_range_C_mul_X_pow' h).symm

theorem equal (hz : z ≠ 0) (hw : w ≠ 0) (hne : z ≠ w) (hm : m = 1 ∨ m = 2)
    (hM : M.natDegree < 3*m) (hF : F.natDegree < 3*m)
    (he : ∀ t ∈ [z,w,0], M.eval t = F.eval t)
    (hd : m = 2 → ∀ t ∈ [z,w,0], (derivative M).eval t = (derivative F).eval t) :
    M = F := by
  by_contra h
  have hn := sub_ne_zero.mpr h
  have hv (t : K) (ht : t ∈ [z,w,0]) : m ≤ (M-F).rootMultiplicity t := by
    have hh : (M-F).IsRoot t := by rw [IsRoot,eval_sub,he t ht,sub_self]
    rcases hm with rfl|rfl
    · exact (rootMultiplicity_pos hn).mpr hh
    exact (one_lt_rootMultiplicity_iff_isRoot hn).mpr
      ⟨hh,by rw [IsRoot,map_sub,eval_sub,hd rfl t ht,sub_self]⟩
  have := three_orders hn hne hz hw
  have := hv z (by simp)
  have := hv w (by simp)
  have := hv 0 (by simp)
  have := natDegree_sub_le M F
  omega

end Cert

end J2.Eight351
