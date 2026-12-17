module

public import J2.Mother26.Angle.Rows

/-! # Identifying the candidate coefficients with those of the actual angle

For 1 ≤ n ≤ 11 the determinant of the two Euler rows is
27² + 135 n − 6 n². Once f and g are determined, the remaining
eleven rows become equations for the six coefficients of l. -/

@[expose] public section
namespace J2.Mother26.Angle
open Polynomial Good

variable {K : Type*} [Field K] {f g l s : Polynomial K} {n : ℕ}
  {F G L : ℕ → K} {m : Model}

theorem balance_other (h : Balance 3 2 27 f g l) :
    (↑(27:ℕ):Polynomial K)*(f*l)-bracket 3 1 f l = (↑(27:ℕ):Polynomial K)*g := by
  apply mul_left_cancel₀ (ne_zero h.g0)
  have ha := h.first
  have hb := h.second
  simp only [bracket,show 3-1 = (2:ℕ) by decide,Nat.cast_one,Nat.cast_ofNat] at ha hb ⊢
  linear_combination ha + f*hb

theorem euler_coeff (a : ℕ) (f l : Polynomial K) (n : ℕ) :
    euler a f.coeff l.coeff n =
      ((↑(27:ℕ):Polynomial K)*(f*l)-bracket a 1 f l).coeff n := by
  rw [coeff_sub,coeff_natCast_mul,bracket_eq,GD.theta_sum,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i*l.coeff j),
    Finset.mul_sum,← Finset.sum_sub_distrib]
  unfold euler convolve
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast
  ring

theorem square_coeff (f : Polynomial K) (n : ℕ) : square f.coeff n = (f^2).coeff n := by
  rw [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => f.coeff i*f.coeff j)]
  simp [square,convolve]

theorem euler_step (a : ℕ) (hl : L 0 = 1) (h : ∀ i < n, F i = G i) :
    euler a F L n - euler a G L n = (27-(a:K)*n)*(F n-G n) := by
  unfold euler convolve
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem n (by simp)]
  · simp only [tsub_self,Nat.cast_zero,add_zero,hl,mul_one,mul_sub]
  intro i hi hne
  rw [Finset.mem_range] at hi
  rw [h i (by omega),sub_self]

theorem square_step (hn : 0 < n) (hf : F 0 = 1) (hg : G 0 = 1)
    (h : ∀ i < n, F i = G i) : square F n - square G n = 2*(F n-G n) := by
  unfold square convolve
  rw [← Finset.sum_sub_distrib,Finset.sum_range_succ,Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr hn)]
  · simp only [tsub_self,Nat.sub_zero,hf,hg]
    ring
  intro i hi hne
  rw [Finset.mem_range] at hi
  rw [h i hi,h (n-i) (by omega),sub_self]

structure Reduced (f g l s : Polynomial K) : Prop where
  balance : Balance 3 2 27 f g l
  jet : GD.Jet 1 2 12 f s
  df : f.natDegree ≤ 11
  dg : g.natDegree ≤ 16
  dl : l.natDegree = 6

variable [CharP K 37]

private theorem nz27 (K : Type*) [Field K] [CharP K 37] : (27 : K) ≠ 0 := by
  rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff K 37]
  decide

set_option maxHeartbeats 800000 in
theorem Reduced.identify (h : Reduced f g l s) (hm : m.check = true) :
    Holds l.coeff m.inputs ∧ ∀ i ≤ 11, Encodes l.coeff i (m.S i) (s.coeff i) := by
  obtain ⟨F,hF,f₀,df⟩ := line_exists l.coeff 11 m.f
  obtain ⟨G,hG,g₀,dg⟩ := line_exists l.coeff 16 m.g
  obtain ⟨S,hS,s₀,_⟩ := line_exists l.coeff 11 m.k
  obtain ⟨E,hE,de⟩ := error_exists l.coeff m
  have hl := aux_rep h.balance.l0 h.dl.le
  have checked {n : ℕ} := Model.read (n := n) hm hF hG hS hE hl
  have hs₀ : s.coeff 0 = 1 := (coeff_zero_eq_eval_zero _).trans h.jet.value
  have main (n : ℕ) (hb : n ≤ 22) :
      F n = f.coeff n ∧ G n = g.coeff n ∧ E n = 0 ∧ (n ≤ 11 → S n = s.coeff n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · subst n
        exact ⟨f₀.trans h.balance.f0.symm,g₀.trans h.balance.g0.symm,de _ (by decide),
          fun _ => s₀.trans hs₀.symm⟩
      have hp : 0 < n := Nat.pos_of_ne_zero hn
      obtain ⟨hu,hv,hs⟩ := checked hp hb
      have hi (i : ℕ) (hi : i < n) := ih i hi (by omega)
      have hf' (i : ℕ) (hi' : i < n) := (hi i hi').1
      have hg' (i : ℕ) (hi' : i < n) := (hi i hi').2.1
      have ha := euler_step 3 h.balance.l0 hf'
      have hc := euler_step 2 h.balance.l0 hg'
      have hd := square_step hp f₀ h.balance.f0 hf'
      rw [hu,euler_coeff,balance_other h.balance,coeff_natCast_mul] at ha
      rw [hv,euler_coeff,h.balance.second,coeff_natCast_mul,show 3-1 = (2:ℕ) by decide,
        ← square_coeff] at hc
      push_cast at ha hc
      have he : F n = f.coeff n := by
        by_cases ht : n ≤ 11
        · have hz := (hs ht).2
          rw [de n (by omega)] at hc
          apply mul_left_cancel₀ hz
          linear_combination (27-2*(n:K))*ha + 27*hc - 27*27*hd
        rw [df n (by omega),coeff_eq_zero_of_natDegree_lt (h.df.trans_lt (by omega))]
      have hiG : G n = g.coeff n := by
        rw [he,sub_self,mul_zero,sub_eq_zero] at ha
        exact mul_left_cancel₀ (nz27 K) ha
      refine ⟨he,hiG,?_,fun ht => ?_⟩
      · rw [hiG,sub_self,mul_zero] at hc
        rw [he,sub_self,mul_zero,sub_eq_zero] at hd
        apply mul_left_cancel₀ (nz27 K)
        rw [hd] at hc
        linear_combination hc
      have ht' := square_step hp s₀ hs₀ (fun i hi' => (hi i hi').2.2.2 (by omega))
      have hj := X_pow_dvd_iff.mp h.jet.agree n (by omega)
      rw [coeff_sub,pow_one,sub_eq_zero] at hj
      rw [(hs ht).1,he,square_coeff,hj,sub_self] at ht'
      exact sub_eq_zero.mp ((mul_eq_zero.mp ht'.symm).resolve_left (by
        change (2:K) ≠ 0
        rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff K 37]; decide))
  constructor
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    rw [List.mem_reverse,List.mem_range] at hj
    have hz := hE (j+12)
    rw [(main (j+12) (by omega)).2.2.1] at hz
    exact hz
  intro i hi
  rw [← (main i (by omega)).2.2.2 hi]
  exact hS i

end J2.Mother26.Angle
