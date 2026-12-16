module

public import J2.TripleSixteen.System

/-! # The top rows of the two differential equations determine the auxiliary polynomials -/

@[expose] public section
noncomputable section
namespace J2.TripleSixteen
open Polynomial GD

variable {K : Type*} [Field K] {A H L D T : K[X]} {J c b u : K} {n h l d t : ℕ}
variable {U V : K[X]}

structure Sizes (n h l d : ℕ) : Prop where
  weight : n+h+l = 12
  clock : 5*n = h+4*l
  extra : n+d = 3*l+1
  small : d < 5*n
  bound : 5*n < 37
  above : 1 < n+h
  pos : 0 < l

def first (A H L : K[X]) := theta 5 1 A H * L - 4 * ((A*H)*GD.radial L)
def second (A L D : K[X]) := theta 5 1 A D - 11 * (X*L^3)

theorem System.first_zero (s : System n h l d A H L D) (i : ℕ) (hi : 1 < i) :
    (first A H L).coeff i = 0 := by
  obtain ⟨c,hc⟩ := s.clock
  have he : first A H L = C c*X^1 := by
    rw [first,theta_eq,GD.radial,← hc]
    push_cast
    ring
  rw [he,coeff_C_mul_X_pow,ite_eq_right (by omega)]

theorem System.second_zero (s : System n h l d A H L D) :
    second A L D = 0 := by
  rw [second,theta_eq]
  push_cast
  linear_combination -X*s.extra

theorem first_top (ha : A.Monic) (hh : H.Monic) (U : K[X]) :
    (first A H U).coeff (A.natDegree+H.natDegree+U.natDegree) =
      (5*A.natDegree-H.natDegree-4*U.natDegree:K)*U.leadingCoeff := by
  rw [first,coeff_sub,coeff_ofNat_mul,coeff_mul_add_eq_of_natDegree_le (theta_le ..) le_rfl,
    theta_top,coeff_mul_add_eq_of_natDegree_le natDegree_mul_le (GD.radial_le _),
    coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl,GD.radial_coeff,
    coeff_natDegree,coeff_natDegree,coeff_natDegree,ha.leadingCoeff,hh.leadingCoeff]
  push_cast
  ring

variable [CharP K 37]

private theorem sub_ne {i j : ℕ} (h : j < i) (hi : i < 37) : (i:K)-j ≠ 0 := by
  rw [← Nat.cast_sub h.le,Ne,CharP.cast_eq_zero_iff K 37]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

/-- A monic candidate is determined by the top l nonconstant equations.
The triangular factors are 4, 8, ..., 4l. -/
theorem System.determine_L (s : System n h l d A H L D) (sz : Sizes n h l d)
    (hu : U.natDegree ≤ l) (ht : U.coeff l = 1)
    (hz : ∀ i < l, (first A H U).coeff (n+h+i) = 0) : L = U := by
  by_contra he
  have hn := sub_ne_zero.mpr he
  have hl := degree_drop ((natDegree_sub_le L U).trans (max_le s.dl.le hu))
    (by rw [coeff_sub,ht,← s.dl,coeff_natDegree,s.ml.leadingCoeff,sub_self]) sz.pos
  have hs := first_top s.ma s.mh (L-U)
  have hj : first A H (L-U) = first A H L - first A H U := by
    simp only [first,GD.radial,map_sub]
    ring
  rw [s.da,s.dh,hj,coeff_sub,s.first_zero _ (by have := sz.above; omega),hz _ hl,
    sub_zero] at hs
  have h0 := sub_ne (j := h+4*(L-U).natDegree) (by have := sz.clock; omega) sz.bound (K := K)
  push_cast at h0
  rw [← sub_sub] at h0
  exact mul_ne_zero h0 (leadingCoeff_ne_zero.mpr hn) hs.symm

/-- The additional primitive has no resonance in these degrees. -/
theorem System.determine_D (s : System n h l d A H L D) (sz : Sizes n h l d)
    (hv : V.natDegree ≤ d) (hz : ∀ i ≤ d, (second A L V).coeff (n+i) = 0) : D = V := by
  by_contra he
  have hn := sub_ne_zero.mpr he
  have hl := (natDegree_sub_le D V).trans (max_le s.dd.le hv)
  have hs := theta_top 5 1 A (D-V)
  have hj : theta 5 1 A (D-V) = second A L D - second A L V := by
    rw [theta_sub,second,second]
    ring
  rw [s.da,hj,coeff_sub,s.second_zero,coeff_zero,hz _ hl,sub_zero,s.ma.leadingCoeff,
    mul_one,Nat.cast_ofNat,Nat.cast_one,one_mul] at hs
  have h0 := sub_ne (hl.trans_lt sz.small) sz.bound (K := K)
  push_cast at h0
  exact mul_ne_zero h0 (leadingCoeff_ne_zero.mpr hn) hs.symm

omit [CharP K 37] in
theorem radial_power (i : ℕ) : GD.radial (X^i : K[X]) = (i:K[X])*X^i := by
  ext j
  rw [GD.radial_coeff,coeff_natCast_mul,coeff_X_pow]
  split
  · subst j; rfl
  · simp

theorem System.rigid (s : System n h l d A H L D) (sz : Sizes n h l d)
    (hv : Visible A H L D) (ha : A = X^n) (hh : H = X^h) : False := by
  have hl : L = X^l := by
    refine s.determine_L sz (by rw [natDegree_X_pow]) (by simp) ?_
    intro i _
    have hw : (5:K[X])*n = h+4*l := by
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using
        congrArg (fun i : ℕ => (i:K[X])) sz.clock
    have he : first A H (X^l) = 0 := by
      rw [ha,hh,first,theta,radial_power,radial_power,radial_power]
      push_cast
      linear_combination X^n*X^h*X^l*hw
    rw [he,coeff_zero]
  have hd : D = X^d := by
    refine s.determine_D sz (by rw [natDegree_X_pow]) ?_
    intro i _
    have hw : (5:K[X])*n = d+11 := by
      have := sz.weight
      have := sz.extra
      have := sz.clock
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using
        congrArg (fun i : ℕ => (i:K[X])) (by omega : 5*n = d+11)
    have hp : (X:K[X])*(X^l)^3 = X^n*X^d := by
      rw [← pow_add,sz.extra,Nat.mul_comm 3 l,pow_succ' X (l*3),pow_mul]
    have he : second A L (X^d) = 0 := by
      rw [ha,hl,second,theta,radial_power,radial_power,hp]
      push_cast
      linear_combination X^n*X^d*hw
    rw [he,coeff_zero]
  rw [Visible,s.da,s.dh,s.dl,s.dd] at hv
  exact hv.elim (· ha) fun h => h.elim (· hh) fun h => h.elim (· hl) (· hd)

end J2.TripleSixteen
