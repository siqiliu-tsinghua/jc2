module

public import J2.Approx.Overlap
public import J2.Approx.WeightedLift
public import J2.TwoHundred.Seven.Reverse

/-! # Overlapping power approximations at two blocks of width two -/

@[expose] public section
noncomputable section
namespace J2.Approx
open Polynomial Residue

variable {K : Type*} [Field K] {P S T : Plane K} {m e k n i j u q r : ℕ}

theorem monic_level {γ : ℤ} (hp : Level (dir 1 γ) P m) (hg : 0 < γ)
    (hm : (border P).Monic) (hd : (border P).natDegree = m) : MonicY P m := by
  refine ⟨hp.axis_of_level hg,?_⟩
  rw [hp.slice_corner,← hd,coeff_natDegree,hm.leadingCoeff,map_one]

/-- Each reverse block has multiplicity k and remains a single
    center to width two. An e-th root of the n-th power then exists
    through one row beyond its degree. -/
theorem reverse_lift [CharZero K] [IsAlgClosed K] (he : 1 < e) (hn : 0 < n)
    (hk : 2*k = 5*e) (hdv : e ∣ n*k) (hp : Level (dir 1 2) P (5*e))
    (hm : MonicY P (5*e))
    (hr : ∀ b : K, 0 < (border (invert 2 (5*e) P)).rootMultiplicity b →
      (border (invert 2 (5*e) P)).rootMultiplicity b = k)
    (hw : ∀ b : K, Starts (center b (invert 2 (5*e) P)) k →
      ∃ d, Bound (inward 2 1) (subst (x K) (shiftY 1 d) (center b (invert 2 (5*e) P)))
        (-((2:ℤ)*k))) :
    ∃ T, MonicY T (5*n) ∧ Level (dir 1 2) T (5*n) ∧
      x K^(5*n+2) ∣ (invert 2 (5*e) P)^n-T^e := by
  let V := invert 2 (5*e) P
  have hm' : MonicY V (5*e) := hm.invert hp
  obtain ⟨f,hf,h₀⟩ := monic_pow_of_orders (hm'.border_monic.pow n) (by omega : 0 < e) (by
    intro b
    rw [order_pow hm'.border_monic.ne_zero]
    rcases Nat.eq_zero_or_pos ((border V).rootMultiplicity b) with hb|hb
    · simp [hb]
    rw [show (border V).rootMultiplicity b = k from hr _ hb]
    exact hdv)
  have hd : f.natDegree = 5*n := by
    have hh := congrArg natDegree h₀
    rw [natDegree_pow,natDegree_pow,hm'.border_degree] at hh
    apply Nat.mul_left_cancel (by omega : 0 < e)
    rw [← hh]; ring
  have hv : Level (dir 1 2) (V^n) (e*(5*n)) := by
    convert hp.invert_level.pow n using 1
    · rfl
    · push_cast; ring
  obtain ⟨T,ht,hl,hdv⟩ := lift_bounded (l := 5*n+2) he
    hf.ne_zero hd (by rw [map_pow,h₀]) (by decide) hv (by
      intro q g hq' hrow
      apply GD.dvd_of_orders (pow_ne_zero _ hf.ne_zero)
      intro b
      have ho := congrArg (fun p : Polynomial K => p.rootMultiplicity b) h₀
      rw [order_pow hm'.border_monic.ne_zero,order_pow hf.ne_zero] at ho
      rw [order_pow hf.ne_zero,Nat.sub_mul,one_mul]
      rcases Nat.eq_zero_or_pos ((border V).rootMultiplicity b) with hb|hb
      · rw [hb,mul_zero] at ho
        omega
      have hm'' : (border V).rootMultiplicity b = k := hr _ hb
      rw [hm''] at ho
      have hs := row_center_starts hm'.border_monic.ne_zero hm''
      obtain ⟨d,hu⟩ := hw b hs
      have hs' := (hs.shift (show border (shiftY 1 d) = X by simp [shiftY])).pow n
      have hh' := hu.pow n
      have hl' := (hrow.at_center b).shift (by decide : 0 < 1) d
      rw [map_pow,map_pow] at hl'
      rw [ho] at hs'
      rw [show (n:ℤ)* -(2*(k:ℤ)) = -((↑(2:ℕ):ℤ)*↑(e*f.rootMultiplicity b:ℕ)) by
        rw [← ho]; push_cast; ring] at hh'
      have hdeg : 2*f.rootMultiplicity b = 5*n := by
        apply Nat.mul_left_cancel (by omega : 0 < e)
        rw [mul_left_comm,← ho,mul_left_comm, hk]
        ring
      rw [rootMultiplicity_eq_natTrailingDegree (p := g)]
      have := hl'.initial_order (a := 2) (b := 1) he (by omega) hs' hh' (by decide)
      rw [Nat.sub_mul,one_mul] at this
      omega)
  exact ⟨T,monic_level hl (by decide) (ht.symm ▸ hf) (by rw [ht,hd]),hl,hdv⟩

private theorem flip (hq : Level (dir 1 2) P (5*e)) (n : ℕ) :
    invert 2 (e*(5*n+4)) (y K^(4*e)*P^n) = y K^(4*e)*(invert 2 (5*e) P)^n := by
  let w := dir 1 2
  have hy := (bound_y K w).pow (4*e)
  have ht : reindex w (↑(4*e:ℕ)*w 1) 1 (y K^(4*e)) = y K^(4*e) := by
    rw [show y K^(4*e) = MvPolynomial.monomial (idx 0 (4*e)) 1 by simp [monomial_pair],
      reindex_monomial,wt_idx,idx_right]
    norm_num [w]
  change Level w P (5*e) at hq
  change reindex w (↑(e*(5*n+4):ℕ)*w 1) 1 _ = y K^(4*e)*(reindex w (↑(5*e:ℕ)*w 1) 1 P)^n
  rw [show (↑(e*(5*n+4):ℕ):ℤ)*w 1 = ↑(4*e:ℕ)*w 1 + n*(↑(5*e:ℕ)*w 1) by
    push_cast; ring,hy.reindex_mul (hq.pow n),ht,hq.reindex_pow]

/-- Multiplying the forward root by the fourth power of y makes
    the terms below it vanish wherever the backward root agrees. -/
theorem reverse_gap [CharZero K] (he : 0 < e) (hq : Level (dir 1 2) P (5*e))
    (hm : MonicY T (5*n)) (hT : Level (dir 1 2) T (5*n))
    (hv : x K^r ∣ (invert 2 (5*e) P)^n-T^e)
    (hS : MonicY S (5*n+4)) (hl : Level (dir 1 2) S (5*n+4))
    (hd : x K^q ∣ y K^(4*e)*P^n-S^e)
    (hi : i < q) (hu : u < r) (hj : j < 4)
    (ht : i+u+j*2 = (5*n+4)*2) : entry S i j = 0 := by
  have hp : Level (dir 1 2) (y K^(4*e)*P^n) (e*(5*n+4)) := by
    convert ((bound_y K _).pow (4*e)).mul (hq.pow n) using 1
    push_cast; ring
  have ht' : Level (dir 1 2) (y K^4*T) (5*n+4) := by
    convert ((bound_y K _).pow 4).mul hT using 1
    push_cast; ring
  have hY : MonicY (y K^4*T) (5*n+4) := by
    rw [add_comm]
    exact MonicY.mul ⟨bound_y_pow _ _,by rw [slice_y_pow,ite_eq_left rfl]⟩ hm
  have hv' : x K^r ∣ invert 2 (e*(5*n+4)) (y K^(4*e)*P^n)-(y K^4*T)^e := by
    rw [flip hq,mul_pow,← pow_mul,← mul_sub]
    exact hv.mul_left _
  rw [Approx.overlap (γ := 2) (by decide) he hp hl ht' hS hY hd hv' hi hu ht,
    ← slice_coeff,slice_mul]
  have hh' (l : ℕ) (hl' : l ∈ Finset.range (j+1)) : slice (y K^4) l = 0 := by
    rw [slice_y_pow,ite_eq_right (by have := Finset.mem_range.mp hl'; omega)]
  rw [Finset.sum_eq_zero (fun l hl' => by rw [hh' l hl',zero_mul]),coeff_zero]

end J2.Approx
