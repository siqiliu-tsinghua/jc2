module

public import J2.ThreeFives.Cert.Series
public import J2.ThreeFives.Reduction

/-! # Read the normalized coefficients into the two verified jet tables -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open Check
variable {K : Type*} [Field K] [CharP K 71] {f g H : Polynomial K}
namespace Cert

def point (f : Polynomial K) : ℕ → K
  | 2 => f.coeff 1
  | 3 => f.coeff 2
  | 5 => f.coeff 3
  | 7 => f.coeff 4
  | 11 => f.coeff 5
  | 13 => f.coeff 6
  | 17 => f.coeff 7
  | _ => 0

omit [CharP K 71] in
theorem value_label (hf : f.coeff 0 = 1) (hd : f.natDegree = 7) (j : ℕ) :
    value (point f) (label j) = f.coeff j := by
  match j with
  | 0 => rw [label,value_one,hf]
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rw [label,value_prime _ (by decide)]; rfl
  | j+8 =>
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    rfl

theorem read_four (h : Reduced f g H) (i : ℕ) (hi : i < 17) :
    eval (point f) (four i) = g.coeff i :=
  eval_jet h.four (by decide) (by decide) (by decide) (value_label h.four.f0 h.df)
    rfl four_test i hi

theorem read_five (h : Reduced f g H) (i : ℕ) :
    eval (point f) (five i) = H.coeff i := by
  by_cases hi : i < 13
  · exact eval_jet h.five (by decide) (by decide) (by decide)
      (value_label h.five.f0 h.df) rfl five_test i hi
  have hd := h.dH
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),show i = i-13+13 by omega]
  rfl

theorem read_euler (h : Reduced f g H) (i : ℕ) :
    eval (point f) (jetRow 5 3 label five i) = (TwoHundred.Seven.euler 5 f H).coeff i := by
  rw [eval_jetRow 5 3 _ h.five.f0 (value_label h.five.f0 h.df)
    (fun j _ => read_five h j),read_five h,sub_self,mul_zero,add_zero,TwoHundred.Seven.euler_eq]

def colD (i : ℕ) :=
  foldSums ((List.range (i+1)).map fun j =>
    times (label j,1) (jetRow 5 3 label five (i+13-j)))

theorem read_tail (h : Reduced f g H) (i : ℕ) :
    eval (point f) (colD i) = tail f H i := by
  rw [colD,eval_range,tail,product_coeff]
  simp only [eval_times,value_label h.four.f0 h.df,read_euler h,Int.cast_one,one_mul]
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro j hj hj'
  rw [Finset.mem_range] at hj
  rw [Finset.mem_range] at hj'
  rw [TwoHundred.Seven.euler_eq,Polynomial.X_pow_dvd_iff.mp h.five.gap _ (by omega),mul_zero]

def quad (w : Weight) (i : ℕ) :=
  foldSums ((List.range (i+1)).map fun j => [(label j*label (i-j),w j (i-j))])

omit [CharP K 71] in
theorem read_quad (h : Reduced f g H) (w : Weight) (i : ℕ) :
    eval (point f) (quad w i) = column w f i := by
  rw [quad,eval_range,column]
  simp only [eval,value_mul,value_label h.four.f0 h.df,add_zero,mul_assoc]

theorem missing (h : Reduced f g H) (i : ℕ) (lo : 11 ≤ i) (hi : i < 17) :
    eval (point f) (four i) = 0 := by
  rw [read_four h i hi]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [h.dg]; omega)

end Cert
end J2.ThreeFives
