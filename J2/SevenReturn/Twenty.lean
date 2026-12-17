module

public import J2.SevenReturn.Expansion
public import J2.Approx.PowerRow

/-! # Simultaneous contact at the simple and triple roots through order twenty -/

@[expose] public section
noncomputable section
namespace J2.SevenReturn
open Polynomial TwinTwelve Residue CommonRow

variable {K : Type*} [Field K] {P Q S T V U R W : Plane K} {J L N a b c d t : K}
    {m n e k i j : ℕ} {f g : Polynomial K}

theorem start_six (hp : border P = lead K^2) : Starts P (2*3) := by
  constructor
  · rw [hp]; exact pow_ne_zero _ lead_monic.ne_zero
  rw [hp,← row_order_zero,order_pow lead_monic.ne_zero,lead_zero]

theorem inward_bound (hp : Bound (dir 1 4) P 32) (hs : Bound (dir 1 (-1)) P 2) :
    Bound (inward 5 1) (rev 32 P) (-30) := by
  intro d hd
  obtain ⟨v,hv,rfl⟩ := reindex_hit hd
  have ht := hs v hv
  rw [wt_dir] at ht
  rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hp v hv)),wt_dir]
  omega

theorem weight_back {w : ℤ} (hp : Bound (dir 1 4) P w)
    (he : x K^n ∣ rev w P) : Bound (dir 1 4) P (w-n) := by
  intro v hv
  by_contra! hh
  have hf : (w-wt (dir 1 4) v).toNat < n := by
    have := hp v hv
    omega
  have hg := x_dvd_entry he hf (v 1)
  rw [rev,hp.reindex_entry (i := v 0) (by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hp v hv)),wt_dir]; omega),entry,idx_eta] at hg
  exact MvPolynomial.mem_support_iff.mp hv hg

variable [CharZero K] [IsAlgClosed K]

theorem reach_twenty (hp : border P = lead K^2) (hq : border Q = lead K^3)
    (ht : border T = lead K) (hs : Bound (inward 5 1) P (-30))
    (hl : Low (P-T^2) 4) (he : x K^60 ∣ Q^2-P^3) :
    x K^20 ∣ P-T^2 := by
  by_cases hz : P-T^2 = 0
  · rw [hz]; exact dvd_zero _
  obtain ⟨i,U,hr,hu⟩ := first_nonzero_row hz
  by_cases hi : 20 ≤ i
  · rw [hr]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _
  have hn : 0 < i := by
    by_contra! h
    have hh := congrArg border hr
    rw [show i = 0 by omega,pow_zero,one_mul,map_sub,map_pow,hp,ht,sub_self] at hh
    exact hu hh.symm
  have hd := square_error hp hq ht lead_monic.ne_zero
    ((pow_dvd_pow (x K) (show i*2+1 ≤ 60 by omega)).trans he) hr
  have h₁ := rootMultiplicity_le_rootMultiplicity_of_dvd (pow_ne_zero 2 hu) hd 1
  rw [lead_one,order_pow hu] at h₁
  have hw : PowerRow 2 P i (border U) := ⟨hn,hu,T,U,hr,rfl⟩
  have h₂ := hw.initial_order (by decide) (by decide) (start_six hp)
    (a := 5) (b := 1) hs (by decide)
  have h₀ := Cover.two_orders hu (zero_ne_one : (0:K) ≠ 1)
  rw [row_order_zero] at h₀
  have hv := (entry_row U i _).trans_ne
    (show (border U).coeff (border U).natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hu)
  rw [← hr] at hv
  have hlow := hl _ (MvPolynomial.mem_support_iff.mpr hv)
  rw [wt_axis,idx_right] at hlow
  omega

end J2.SevenReturn
