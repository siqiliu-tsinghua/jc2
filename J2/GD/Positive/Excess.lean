module

public import J2.GD.Positive.Ratio
public import J2.GD.Count

/-!
# The coefficient-degree test for a positive clock

If δ divides the denominator and every scaled order, remove the δ-th
power from f^m/h^n. In the reduced quotient, only the excess at heavy
points contributes to the numerator.
-/

@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
namespace J2
open GD

variable {K : Type*} [Field K] {f h U V G M N : Polynomial K} {a c : K} {m n d b : ℕ}

theorem Clock.ratio (e : Clock m n f h c) : LogRatio h (f^m) (h^n) c := by
  refine ⟨pow_ne_zero _ e.nz,pow_ne_zero _ e.nonzero,e.source,?_⟩
  apply mul_left_cancel₀ e.nz
  linear_combination f^m*h^n*e.eqn + h*h^n*scaled_derivative_pow f m -
    f*f^m*scaled_derivative_pow h n

variable [CharZero K]

theorem Clock.excess_at (e : Clock m n f h c) (hd : 0 < d) (hn : n = d*b)
    (hu : f^m = C a*(G*M)^d) (hv : h^b = G*N)
    (hr : IsRelPrime M N) (z : K) :
    d*M.rootMultiplicity z ≤ m*f.rootMultiplicity z-n := by
  have h₀ : C a*(G*M)^d ≠ 0 := hu ▸ pow_ne_zero _ e.nz
  have h₁ : G*M ≠ 0 := fun hz => h₀ (by rw [hz,zero_pow hd.ne',mul_zero])
  have h₂ : G*N ≠ 0 := hv ▸ pow_ne_zero _ e.nonzero
  have hm := congrArg (rootMultiplicity z) hu
  rw [order_pow e.nz,rootMultiplicity_mul h₀,rootMultiplicity_C,zero_add,order_pow h₁,
    rootMultiplicity_mul h₁] at hm
  have ht := congrArg (rootMultiplicity z) hv
  rw [order_pow e.nonzero,rootMultiplicity_mul h₂] at ht
  by_cases hz : 0 < M.rootMultiplicity z
  · have hs : 0 < f.rootMultiplicity z := by
      have hp := Nat.mul_pos hd (show 0 < G.rootMultiplicity z+M.rootMultiplicity z by omega)
      exact Nat.pos_of_mul_pos_left (hm.symm ▸ hp : 0 < m*f.rootMultiplicity z)
    have hh := (rootMultiplicity_pos e.nonzero).mpr (e.at_root ((rootMultiplicity_pos e.nz).mp hs)).1
    have hn₀ : N.rootMultiplicity z = 0 := rootMultiplicity_eq_zero
      (prime_eval hr.symm ((rootMultiplicity_pos (right_ne_zero_of_mul h₁)).mp hz))
    rw [hn₀,add_zero] at ht
    have hl := Nat.mul_le_mul_left d (Nat.le_mul_of_pos_right b hh)
    rw [ht] at hl
    rw [Nat.mul_add] at hm
    omega
  rw [show M.rootMultiplicity z = 0 by omega,mul_zero]
  exact Nat.zero_le _

variable [IsAlgClosed K]

theorem Clock.excess (e : Clock m n f h c) (hf : 0 < f.natDegree) (hd : 0 < d)
    (hn : d ∣ n) (ho : ∀ z : K, d ∣ m*f.rootMultiplicity z) :
    d*(h.natDegree-1) ≤ ∑ z ∈ f.roots.toFinset, (m*f.rootMultiplicity z-n) := by
  by_cases hh : h.natDegree ≤ 1
  · rw [Nat.sub_eq_zero_of_le hh,mul_zero]; exact Nat.zero_le _
  obtain ⟨b,hb⟩ := hn
  obtain ⟨a,U,ha,hu⟩ := pow_of_orders (n := d) (pow_ne_zero m e.nz)
    (by intro z; rw [order_pow e.nz]; exact ho z)
  have hv : h^n = (h^b)^d := by rw [← pow_mul,mul_comm b,hb]
  have ht := e.ratio
  rw [hu,hv] at ht
  obtain ⟨M,N,G,h₁,h₂,hr,he⟩ := (ht.extract hd).reduce
  rw [h₁] at hu
  have hg : G ≠ 0 := left_ne_zero_of_mul (show G*N ≠ 0 by rw [← h₂]; exact pow_ne_zero _ e.nonzero)
  have hl : M.natDegree = N.natDegree := by
    have hu' := congrArg natDegree hu
    rw [natDegree_pow,natDegree_C_mul ha,natDegree_pow,natDegree_mul hg he.left,
      e.degree hf (lt_of_not_ge hh),hb,mul_assoc] at hu'
    have hv' := congrArg natDegree h₂
    rw [natDegree_pow,natDegree_mul hg he.right] at hv'
    rw [hv'] at hu'
    exact (Nat.add_left_cancel (Nat.mul_left_cancel hd hu')).symm
  have hle := he.size hl
  have hx := e.excess_at hd hb hu h₂ hr
  have hsub : M.roots.toFinset ⊆ f.roots.toFinset := by
    intro z hz
    rw [root_mem he.left] at hz
    rw [root_mem e.nz]
    have := (Nat.mul_pos hd hz).trans_le (hx z)
    by_contra! h₀
    rw [show f.rootMultiplicity z = 0 by omega,mul_zero] at this
    omega
  calc
    _ ≤ d*M.natDegree := Nat.mul_le_mul_left _ (by omega)
    _ = ∑ z ∈ M.roots.toFinset, d*M.rootMultiplicity z := by
      rw [← Finset.mul_sum,degree_sum]
    _ = ∑ z ∈ f.roots.toFinset, d*M.rootMultiplicity z := Finset.sum_subset hsub (by
      intro z _ hz
      rw [root_mem he.left] at hz
      rw [show M.rootMultiplicity z = 0 by omega,mul_zero])
    _ ≤ _ := Finset.sum_le_sum fun z _ => hx z

end J2
