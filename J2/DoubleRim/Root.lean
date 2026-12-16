module

public import J2.DoubleRim.Division
public import J2.Approx.Root

/-! # A monic approximate square root preserving both horizontal bounds -/

@[expose] public section
noncomputable section
namespace J2.Rim
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q S W : Plane K} {d : K} {m k n : ℕ}

theorem C_mul (h : Rim m P d) (b : K) : Rim m (C b*P) d :=
  ⟨h.width.C_mul b,by rw [tilt,map_mul,subst_C];exact h.other.C_mul b,
    fun hd => (h.same hd).C_mul b⟩

theorem power (h : Rim m P d) (n : ℕ) : Rim (n*m) (P^n) d := by
  induction n with
  | zero =>
    rw [pow_zero,zero_mul]
    simpa using horizontal (show (1:Polynomial K).natDegree ≤ 0 by simp) d
  | succ n ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul h

theorem x_power (k : ℕ) (d : K) : Rim k (x K^k) d := by
  have hx : Rim 1 (x K) d :=
    ⟨bound_x _ _,by rw [tilt,subst_x];exact bound_x _ _,fun _ => bound_x _ _⟩
  simpa using hx.power k

theorem height (h : Rim m P d) : Bound (axis 1) P (↑(2*m:ℕ)) := by
  by_cases hz : P = 0
  · rw [hz];exact bound_zero _ _
  obtain ⟨a,ha⟩ := top_exists (axis 1) hz
  obtain ⟨v,hv⟩ := support_nonempty.mpr ha.ne
  obtain ⟨hv,hv'⟩ := mem_face_iff.mp hv
  rw [wt_axis] at hv'
  have he : entry P (v 0) (v 1) ≠ 0 := by
    rw [entry,idx_eta]
    exact mem_support_iff.mp hv
  have := h.leading (ha.bound.mono hv'.ge) he
  exact ha.bound.mono (by omega)

private theorem reduce (hm : MonicY S m) (hb : Bound (axis 1) (S*W) n) :
    Bound (axis 1) W ((n:ℤ)-m) := by
  by_cases hz : W = 0
  · rw [hz]; exact bound_zero _ _
  have hs : Top (axis 1) S m := by
    have h : idx 0 m ∈ S.support :=
      mem_support_iff.mpr (show entry S 0 m ≠ 0 by rw [entry,← border_coeff,hm.border_top];exact one_ne_zero)
    exact top_of_mem hm.bound h (by rw [wt_axis,idx_right])
  obtain ⟨a,ha⟩ := top_exists (axis 1) hz
  have := (hs.mul ha).le hb
  exact ha.bound.mono (by omega)

variable [CharZero K]

/-- Newton correction in vertical degree inside the two width bounds.
Each correction term uses the simultaneous division lemma for both directions. -/
theorem square_root (h : Rim (2*m) P d) (hp : MonicY P (2*(2*m))) (hm : 0 < m) :
    ∃ T, Rim m T d ∧ MonicY T (2*m) ∧ Low (P-T^2) (2*m) := by
  suffices ∀ (S : Plane K) (j : ℕ), Rim m S d → MonicY S (2*m) →
      Bound (axis 1) (P-S^2) j → j < 2*(2*m) →
      ∃ T, Rim m T d ∧ MonicY T (2*m) ∧ Low (P-T^2) (2*m) by
    obtain ⟨S,hs,hS⟩ := basis (2*m) d
    exact this S (2*(2*m)-1) (hS.weaken (by omega)) hs
      ((hp.sub (hs.pow 2)).mono (by omega)) (by omega)
  intro S j hu hs hr hj
  induction j using Nat.strong_induction_on generalizing S with
  | h j ih =>
    by_cases he : 2*m ≤ j
    · obtain ⟨W,hw,_,ht⟩ := step hs hu (h.sub (hu.power 2)) hr he (by omega)
      have hc : Bound (axis 1) (S*W) j := by
        simpa using hr.sub (ht.mono (show (j:ℤ)-1 ≤ j by omega))
      let c := (2:K)⁻¹
      have hv := (reduce hs hc).C_mul c
      have hx : (2:Plane K)*C c = 1 := by
        rw [← map_ofNat (C : K →+* Plane K),← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
      have hd : P-(S+C c*W)^2 = P-S^2-S*W-(C c*W)^2 := by
        linear_combination -S*W*hx
      refine ih (j-1) (by omega) _ (hu.add ((hw.C_mul c).weaken (by omega)))
        (hs.add hv (by omega)) ?_ (by omega)
      rw [hd]
      exact (ht.sub ((hv.pow 2).mono (by omega))).mono (by omega)
    exact ⟨S,hu,hs,hr.mono (by omega)⟩

end J2.Rim
