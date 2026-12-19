module

public import J2.ThreeEightyFour.TwelveSeven

/-! # The six derivative tests determine a short recurrence -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

open scoped Classical
variable {s : Finset K} {R A : K[X]} {u : K → K} {c t : K}

def mean (s : Finset K) (u : K → K) (t : K) (j : ℕ) :=
  ∑ z ∈ s, u z*(z-t)^j

omit [CharZero K] [IsAlgClosed K] in
theorem mean_sum (s : Finset K) (u : K → K) (t : K) (i : ℕ) (hd : A.natDegree < n) :
    (∑ z ∈ s, u z*(z-t)^i*A.eval (z-t)) =
      ∑ j ∈ Finset.range n, A.coeff j*mean s u t (i+j) := by
  conv_lhs => rw [A.as_sum_range_C_mul_X_pow' hd]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mean,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [pow_add]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem Moments.some (h : Moments s R u 5) (hc : s.card = 4) (t : K) (i : ℕ) :
    ¬ ∀ j < 4, mean s u t (i+j) = 0 := by
  intro hh
  obtain ⟨z,hz,hne⟩ : ∃ z ∈ s, z ≠ t := by
    by_contra! he
    have : s.card ≤ 1 := Finset.card_le_one.mpr (fun _ ha _ hb => (he _ ha).trans (he _ hb).symm)
    omega
  let A := (nodes (s.erase z)).comp (X+C t)
  have hd : A.natDegree < 4 := by
    rw [show A = _ from rfl,natDegree_comp,natDegree_X_add_C,nodes_degree,
      Finset.card_erase_of_mem hz,hc]
    decide
  have ht := mean_sum s u t i hd
  rw [Finset.sum_eq_single_of_mem z hz,Finset.sum_eq_zero (fun j hj => by
    rw [hh j (Finset.mem_range.mp hj),mul_zero])] at ht
  · simp [A,eval_comp,h.nz z hz,pow_ne_zero i (sub_ne_zero.mpr hne),nodes_eval (Finset.notMem_erase z s)] at ht
  intro w hw hw'
  simp [A,eval_comp,node_zero (Finset.mem_erase.mpr ⟨hw',hw⟩)]

omit [CharZero K] [IsAlgClosed K] in
theorem Moments.step (h : Moments s R u 5)
    (hr : R = C a*(X-C t)^2+C b*(X-C t)+C c) (hi : i ≤ 5) :
    a*(i+2:K)*mean s u t (i+1) + b*(i+1:K)*mean s u t i +
      c*(i:K)*mean s u t (i-1) = 0 := by
  have hd : ((X-C t)^i).natDegree ≤ 5 := by rw [natDegree_pow,natDegree_X_sub_C,mul_one]; exact hi
  rw [← h.eqn _ hd,mean,mean,mean,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have he : (X-C t)^i*R = C a*(X-C t)^(i+2)+C b*(X-C t)^(i+1)+C c*(X-C t)^i := by
    rw [hr,pow_add,pow_add]
    ring
  rw [he]
  simp only [map_add,derivative_mul,derivative_pow,derivative_X_sub_C,derivative_C,
    eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_zero,eval_one,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_one]
  rw [show i+2-1 = i+1 by omega,show i+1-1 = i by omega]
  ring

omit [IsAlgClosed K] in
theorem Moments.normalize (h : Moments s R u 5) (hc : s.card = 4)
    (hd : R.natDegree ≤ 2) (hn : R ≠ 0) :
    ∃ a t d : K, a ≠ 0 ∧ d ≠ 0 ∧ R = C a*(X-C t)^2+C 0*(X-C t)+C (-a*d) := by
  let a := R.coeff 2
  let b := R.coeff 1
  let c := R.coeff 0
  have he : R = C a*X^2+C b*X+C c := by
    unfold a b c
    conv_lhs => rw [R.as_sum_range_C_mul_X_pow' (by omega : R.natDegree < 3)]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero]
    ring
  have ha : a ≠ 0 := by
    intro ha
    rw [ha,map_zero,zero_mul,zero_add] at he
    by_cases hb : b = 0
    · rw [hb,map_zero,zero_mul,zero_add] at he
      have hc' : c ≠ 0 := by intro hh; simp [he,hh] at hn
      apply h.some hc 0 0
      intro j hj
      have hl : R = C 0*(X-C 0)^2+C 0*(X-C 0)+C c := by simp [he]
      have hw := h.step hl (i := j+1) (by omega)
      have hne : (↑(j+1):K) ≠ 0 := by exact_mod_cast (by omega : j+1 ≠ 0)
      simpa [hc',Nat.cast_add,Nat.cast_one,show (j:K)+1 ≠ 0 by simpa using hne] using hw
    let t := -c/b
    have hl : R = C 0*(X-C t)^2+C b*(X-C t)+C 0 := by
      have hh : b*t = -c := by unfold t; field_simp
      rw [he,mul_sub,← map_mul,hh,map_neg]
      simp
    apply h.some hc t 0
    intro j hj
    have hw := h.step hl (i := j) (by omega)
    have hne : (j:K)+1 ≠ 0 := by exact_mod_cast (by omega : j+1 ≠ 0)
    simpa [hb,hne] using hw
  let t := -b/(2*a)
  let d := t^2-c/a
  have hl : R = C a*(X-C t)^2+C 0*(X-C t)+C (-a*d) := by
    have h₁ : b = -2*a*t := by unfold t;field_simp
    have h₂ : c = a*(t^2-d) := by unfold d;field_simp;ring
    rw [he,h₁,h₂]
    simp only [map_zero,map_mul,map_neg,map_ofNat,map_pow,map_sub]
    ring
  refine ⟨a,t,d,ha,?_,hl⟩
  intro hh
  apply h.some hc t 1
  intro j hj
  have hw := h.step hl (i := j) (by omega)
  have hne : (j:K)+2 ≠ 0 := by exact_mod_cast (by omega : j+2 ≠ 0)
  simpa [ha,hh,hne,Nat.add_comm 1 j] using hw

end J2.ThreeEightyFour.Twelve
