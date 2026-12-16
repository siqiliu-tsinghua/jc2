module

public import J2.Critical.Minimum
public import J2.Fold.Reduction

/-! # An order bound for factors on successive polynomial approximations -/

@[expose] public section
noncomputable section
namespace J2.Critical
open Polynomial IsLocalRing Good

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {R : Subalgebra ℤ K} {c a b d t : K} {i j k n m : ℕ}
    {f g h : K[X]} {F G H : (ResidueField O)[X]}

variable {u : ℕ → ResidueField O}

theorem at_coeff (hd : ∀ j ≤ n, Red O (f.coeff j*d) (u j)) (hg : RedPoly O g G) :
    Red O ((f*g).coeff n*d) (∑ j ∈ Finset.range (n+1), u j * G.coeff (n-j)) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => f.coeff i*g.coeff j),Finset.sum_mul]
  apply Fold.red_range
  intro j hj
  rw [mul_right_comm]
  exact (hd j hj).mul (hg.coeff _)

theorem impossible (hd : ∀ j ≤ i+k, Red O (f.coeff j*d) (u j))
    (hl : ∀ j < i, u j = 0) (hi : u i ≠ 0) (hg : RedPoly O g G) (hh : RedPoly O h H)
    (hm : n < k) (hz : ∀ j < k, G.coeff j = 0) (hk : G.coeff k ≠ 0) (hn : H.coeff 0 ≠ 0)
    (he : ∀ j ≤ i+k, (f*g).coeff j = (C c*(X^n*h)).coeff j) : False := by
  have h₀ := at_coeff (n := n) (fun j hj => hd j (by omega)) hg
  rw [he n (by omega),coeff_C_mul,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,
    Finset.sum_eq_zero (by
      intro j hj
      rw [hz _ (by omega),mul_zero])] at h₀
  have hc : Red O (c*d) 0 := h₀.solve (hh.coeff 0) hn (by ring) (mul_zero _)
  have h₁ := at_coeff hd hg
  rw [he _ le_rfl,coeff_C_mul,mul_right_comm,Finset.sum_eq_single_of_mem i
    (Finset.mem_range.mpr (by omega)) (by
      intro j hj hj'
      rcases lt_or_gt_of_ne hj' with hlt|hlt
      · rw [hl j hlt,zero_mul]
      rw [hz _ (by omega),mul_zero]),Nat.add_sub_cancel_left] at h₁
  exact mul_ne_zero hi hk ((h₁.unique (hc.mul ((RedPoly.var O |>.pow n |>.mul hh).coeff _))).trans
    (zero_mul _))

/-- Along a formally smooth branch, a factor whose reduction is nonzero
    cannot acquire order greater than the exponent on the right. -/
theorem order_bound [IsAlgClosed K] (hR : R.FG) (ho : ∀ x ∈ R, x ∈ O)
    (p q w : ℕ → K[X]) (hp : ∀ i, (p i).coeff i ∈ R)
    (hs : ∀ i m, i ≤ m → (p m).coeff i = (p i).coeff i)
    (hc : c ≠ 0) (hm : n < k)
    (he : ∀ m j, j ≤ m → (p m*q m).coeff j = (C c*(X^n*w m)).coeff j)
    (hg : ∀ m, k ≤ m → ∃ G H, RedPoly O (q m) G ∧ RedPoly O (w m) H ∧
      (∀ j < k, G.coeff j = 0) ∧ G.coeff k ≠ 0 ∧ H.coeff 0 ≠ 0) : False := by
  classical
  have hn : ∃ i, (p i).coeff i ≠ 0 := by
    by_contra! h
    obtain ⟨G,H,_,hw,_,_,hn⟩ := hg k le_rfl
    have ht := he k n hm.le
    rw [coeff_C_mul,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,
      coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (p k).coeff i*(q k).coeff j),Finset.sum_eq_zero (by
          intro j hj
          rw [Finset.mem_range] at hj
          rw [hs j k (by omega),h,zero_mul])] at ht
    exact mul_ne_zero hc ((hw.coeff 0).ne hn) ht.symm
  obtain ⟨d,_,hd,j,hj⟩ := minimum hR ho _ hp hn
  choose u hu using fun i => Red.exists_of_mem (hd i)
  have h₁ : ∃ i, u i ≠ 0 := ⟨j,((hu j).eq (Red.one O) hj).trans_ne one_ne_zero⟩
  let i := Nat.find h₁
  obtain ⟨G,H,hg,hw,hz,hk,hn⟩ := hg (i+k) (by omega)
  exact impossible (i := i) (u := u) (d := d) (f := p (i+k))
    (fun j hj => by rw [hs _ _ hj]; exact hu j)
    (fun _ ht => not_ne_iff.mp (Nat.find_min h₁ ht)) (Nat.find_spec h₁) hg hw
    hm hz hk hn (he _)

end J2.Critical
