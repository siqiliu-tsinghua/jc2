module

public import J2.ThreeEightyFour.TwelveTests
import J2.Poles.Interpolate

/-! # Independent values and derivatives in the seven-degree tests -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

open scoped Classical
variable {s : Finset K} {R A : K[X]} {u : K → K}

omit [IsAlgClosed K] [CharZero K] in
theorem node_zero (hz : z ∈ s) : (nodes s).eval z = 0 := by
  rw [nodes_split hz]
  simp

omit [IsAlgClosed K] [CharZero K] in
theorem Moments.isolate (h : Moments s R u 7) (hc : s.card = 4) (hz : z ∈ s)
    (A : K[X]) (ha : A.natDegree ≤ 1) :
    (derivative (nodes (s.erase z)^2*A*R)).eval z = 0 := by
  have hd : (nodes (s.erase z)^2*A).natDegree ≤ 7 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow,nodes_degree,Finset.card_erase_of_mem hz,hc]
    omega
  have ht := h.eqn _ hd
  rw [Finset.sum_eq_single_of_mem z hz] at ht
  · exact (mul_eq_zero.mp ht).resolve_left (h.nz z hz)
  intro w hw hw'
  have he := node_zero (Finset.mem_erase.mpr ⟨hw',hw⟩)
  simp [derivative_mul,derivative_pow,he]

omit [IsAlgClosed K] [CharZero K] in
theorem Moments.seven (h : Moments s R u 7) (hc : s.card = 4) (hd : R.natDegree ≤ 7) :
    R = 0 := by
  have ht : nodes s^2 ∣ R := by
    rw [nodes,← Finset.prod_pow]
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hne =>
      (pairwise_coprime_X_sub_C (s := id) Function.injective_id hne).pow) ?_
    intro z hz
    have hn := nodes_eval (Finset.notMem_erase z s)
    have hr := h.isolate hc hz (X-C z) (natDegree_X_sub_C _).le
    have he : R.eval z = 0 := by
      simpa [derivative_mul,hn] using hr
    obtain ⟨L,hL⟩ := dvd_iff_isRoot.mpr (show R.IsRoot z from he)
    have hm := h.isolate hc hz 1 (by simp)
    have hl : L.eval z = 0 := by
      rw [hL] at hm
      simpa [derivative_mul,hn] using hm
    rw [hL,pow_two]
    exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr hl)
  by_contra hn
  have hh := natDegree_le_of_dvd ht hn
  rw [natDegree_pow,nodes_degree,hc] at hh
  omega

end J2.ThreeEightyFour.Twelve
