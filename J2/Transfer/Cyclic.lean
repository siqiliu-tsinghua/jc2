module

public import J2.Transfer.Paired
public import J2.Transfer.Regular
public import J2.Local.Grid
public import J2.Local.Congruence
public import J2.Local.Right

/-! # Multiplicity bounds in a diagonal chart with cyclic symmetry -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {z J : K}
  {d M E k n : ℕ} {F c : ℤ} {f g : Polynomial K}

theorem Congruent.diagonal (h : Congruent P d M) (hp : Bound (dir 1 1) P M) :
    Grid (reindex (dir 1 1) M 1 P) 0 d 0 := by
  intro m hm
  obtain ⟨u,hu,rfl⟩ := reindex_hit hm
  have hb := hp _ hu
  simp only [wt_dir,mul_one] at hb
  simp only [idx_left,wt_dir,mul_one,Nat.cast_zero,zero_mul,sub_zero,Int.toNat_of_nonneg
    (sub_nonneg.mpr hb)]
  exact (Nat.modEq_iff_dvd.mp (h u hu)) |>.trans (by simp)

theorem Grid.center (h : Grid P 0 d 0) (z : K) : Grid (center z P) 0 d 0 := by
  simpa [Residue.center,shiftY] using h.shift (a := 0) (by simp) z

variable [CharZero K] [IsAlgClosed K]

/-- If the two divisibilities force multiples of the whole exterior order,
cyclic symmetry precludes a first split before reaching the zero level. -/
theorem Arc.cyclic_at {τ : ℤ} (h : Tall P E c f) (hq : Layer 0 1 F Q F g)
    (hj : localJac E F P Q = C J*x K^n) (hJ : J ≠ 0) (hn : (n:ℤ) = E+F-c)
    (hp : Top (dir 1 τ) P M) (hτ : 0 < τ) (hc : τ ≤ c)
    (hs : Grid (reindex (dir 1 τ) M 1 P) 0 d 0) (hd : 0 < d)
    (he : M = E+d*E)
    (hdiv : ∀ j : ℕ, (E:ℤ) ∣ F*j → (E:ℤ) ∣ c*j → E ∣ j)
    (hz : (faceCol (dir 1 τ) M P).rootMultiplicity z = E*k) (hk : 0 < k) :
    Bound (inward d k) (center z (reindex (dir 1 τ) M 1 P)) (-((d:ℤ)*(E*k:ℕ))) := by
  let U := center z (reindex (dir 1 τ) M 1 P)
  have hu : Starts U (E*k) := by
    rw [← hz]
    let v : Arc K τ := ⟨1,1,1,y K+C z,z,by decide,by decide,by decide,by simp,by simp [y]⟩
    exact v.starts hp
  have hE : 0 < E := by exact_mod_cast h.pos
  have hgap : (M:ℤ)-1*E = ↑(d*E:ℕ) := by rw [he,Nat.cast_add,one_mul,add_sub_cancel_left]
  obtain ⟨a,b,ha,hb,hle,hw,hr⟩ := slope hu (Nat.mul_pos hE hk) (Nat.mul_pos hd hE)
  rcases hle.eq_or_lt with heq|hlt
  · apply weaken hw hb
    apply Nat.le_of_mul_le_mul_right _ hE
    apply le_of_eq
    calc
      d*b*E = b*(d*E) := by ring
      _ = a*(E*k) := heq.symm
      _ = k*a*E := by ring
  obtain ⟨hco,hwide⟩ := hr hlt
  let v : Arc K τ := ⟨1,a,b,y K+C z,z,by decide,by exact_mod_cast ha,by exact_mod_cast hb,
    by simp,by simp [y]⟩
  have hv := focus (v := v) (E := E) hp (by
    change 1*(E:ℤ) < M
    rw [← sub_pos,hgap]; positivity) (Nat.mul_pos hE hk) hz hw (by
      change 0 < (b:ℤ)*(M-1*(E:ℤ))-a*↑(E*k:ℕ)
      rw [hgap,sub_pos]; exact_mod_cast hlt)
  let H := front U (E*k) a b
  have ht : Split U U H 1 1 (E*k) a b := by
    refine ⟨hwide.ne,homogeneous_face _ _ _,hwide,hu.front_height ha b,1,1,
      one_ne_zero,one_ne_zero,?_⟩
    simp [H]
  have hg : Grid U 0 d 0 := hs.center z
  have hspacing : Gaps (k+1) (col H) := by
    intro i j hi hj hij
    obtain ⟨q,hq,heq,hdv⟩ := hg.gap (k := E*k) hco hb hi hj hij
    simp only [mul_zero,add_zero] at hdv
    have h₁ : a*k < b*d := Nat.lt_of_mul_lt_mul_right (show a*k*E < b*d*E by
      calc
        a*k*E = a*(E*k) := by ring
        _ < b*(d*E) := hlt
        _ = b*d*E := by ring)
    have h₂ : k < b*q := Nat.lt_of_mul_lt_mul_left (a := a) (by
      rw [mul_left_comm]
      exact h₁.trans_le (Nat.mul_le_mul_left b (Nat.le_of_dvd (Nat.mul_pos ha hq) hdv)))
    omega
  have hz0 : (col H).rootMultiplicity 0 < (col H).natDegree := by
    rw [ht.degree hb]
    exact lt_of_le_of_ne ((order_le_degree _ _).trans_eq (ht.degree hb))
      (fun hh => ht.nonzero_center hb hh rfl)
  obtain ⟨w,_,hw',hm⟩ := hspacing.order_at_zero (ht.col_ne hb) hz0
  have hdv := hv.both h hq hJ hn hj hτ (by change τ ≤ 1*c; simpa using hc) w
  have hl := Nat.le_of_dvd hw' (hdiv _ hdv.1 hdv.2)
  rw [ht.degree hb] at hm
  have : E*k < (k+1)*(col H).rootMultiplicity w := by
    rw [mul_comm E]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) hE).trans_le
      (Nat.mul_le_mul_left _ hl)
  omega

theorem Arc.cyclic (h : Tall P E c f) (hq : Layer 0 1 F Q F g)
    (hj : localJac E F P Q = C J*x K^n) (hJ : J ≠ 0) (hn : (n:ℤ) = E+F-c)
    (hp : Top (dir 1 1) P M) (hs : Congruent P d M) (hd : 0 < d)
    (he : M = E+d*E)
    (hdiv : ∀ j : ℕ, (E:ℤ) ∣ F*j → (E:ℤ) ∣ c*j → E ∣ j)
    (hz : (faceCol (dir 1 1) M P).rootMultiplicity z = E*k) (hk : 0 < k) :
    Bound (inward d k) (center z (reindex (dir 1 1) M 1 P)) (-((d:ℤ)*(E*k:ℕ))) := by
  exact Arc.cyclic_at h hq hj hJ hn hp (by decide) h.defect (hs.diagonal hp.bound)
    hd he hdiv hz hk

end J2
