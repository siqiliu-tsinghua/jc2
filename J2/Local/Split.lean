module

public import J2.Local.Eliminate

/-! # The common base at a strict local cut -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q H : Plane K}
  {r s D c k a b d e : ℕ}

/-- A nonterminal tie produces this data, including the case of one
translated pure power. -/
structure Split (P Q H : Plane K) (r s k a b : ℕ) : Prop where
  ne : H ≠ 0
  hom : IsWeightedHomogeneous (inward a b) H (-((a:ℤ)*k))
  wide : Wide H
  height : Top (axis 1) H k
  powers : ∃ α β : K, α ≠ 0 ∧ β ≠ 0 ∧
    front P (r*k) a b = C α * H^r ∧ front Q (s*k) a b = C β * H^s

theorem Split.col_ne (h : Split P Q H r s k a b) (hb : 0 < b) : col H ≠ 0 :=
  profile_ne h.hom (by decide : (1:Fin 2) ≠ 0) (by rw [inward_zero]; omega) h.ne

theorem Split.degree (h : Split P Q H r s k a b) (hb : 0 < b) : (col H).natDegree = k := by
  have he := profile_top h.hom (by decide : (1:Fin 2) ≠ 0) (by rw [inward_zero]; omega) h.ne
  exact Nat.cast_injective (R := ℤ) (he.unique h.height)

theorem Split.shape (h : Split P Q H r s k a b) {m : Exponent}
    (hm : m ∈ H.support) : b*m 0 + a*m 1 = a*k := by
  have hh := wt_eq_of_mem h.hom hm
  rw [wt_inward,neg_inj] at hh
  exact_mod_cast hh

theorem Split.width (h : Split P Q H r s k a b) (ha : 0 < a) (hb : 0 < b)
    (hc : Nat.Coprime a b) : b ≤ k := by
  have hn : ∃ m ∈ H.support, m 1 < k := by
    by_contra! hm
    apply h.wide.not_mono (i := 0) (j := k)
    apply monoAt_of_unique h.ne
    intro n hn
    have hh := h.shape hn
    have hle := hm n hn
    have hy := Nat.le_of_mul_le_mul_left (by omega : a*n 1 ≤ a*k) ha
    have hx : n 0 = 0 := by
      rw [le_antisymm hy hle] at hh
      by_contra h₀
      have := Nat.mul_pos hb (Nat.pos_of_ne_zero h₀)
      omega
    exact exp_ext (by simp [hx]) (by rw [idx_right]; omega)
  obtain ⟨m,hm,he⟩ := hn
  have hd : b ∣ k-m 1 := by
    apply hc.symm.dvd_of_dvd_mul_left
    rw [Nat.mul_sub,← h.shape hm,Nat.add_sub_cancel]
    exact dvd_mul_right _ _
  exact (Nat.le_of_dvd (by omega) hd).trans (Nat.sub_le _ _)

variable [CharZero K]

theorem Cut.ordinary_commute (u : Cut r s D c k a b d e)
    (hp : IsWeightedHomogeneous (inward a b) P (-((a:ℤ)*(r*k : ℕ))))
    (hq : IsWeightedHomogeneous (inward a b) Q (-((a:ℤ)*(s*k : ℕ))))
    (hj : localJac (↑(r*D : ℕ)) (↑(s*D : ℕ)) P Q = 0) : jac P Q = 0 := by
  have hc := euler_cross hp hq 1
  simp only [flux,show (1:Fin 2) ≠ 0 by decide,ite_false,inward_zero] at hc
  push_cast at hc
  unfold localJac radial at hj
  push_cast at hj
  have ht : (d:Plane K) = b*(D:Plane K) - a*k := by
    have := congrArg (Int.cast : ℤ → Plane K) u.weight_int
    push_cast at this
    exact this
  apply mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr u.dp.ne' : (d:Plane K) ≠ 0)
    (X_ne_zero 0 : x K ≠ 0))
  rw [ht,jac]
  unfold jac at hc
  linear_combination (D:Plane K)*hc + ((a:Plane K)*k)*hj

theorem Chart.split (h : Chart P Q r s D c k) (t : Tie P Q r s k a b)
    (u : Cut r s D c k a b d e) (hlt : e < (r+s)*d) :
    ∃ H : Plane K, Split P Q H r s k a b := by
  have hp := h.first.top t.first
  have hq := h.second.top t.second
  have hj := u.ordinary_commute (homogeneous_face _ _ _) (homogeneous_face _ _ _)
    (h.front_zero t u hlt)
  have hn : 0 < (a:ℤ)*k := by exact_mod_cast Nat.mul_pos t.ap h.kp
  have hf (F : Plane K) (n : ℕ) : IsWeightedHomogeneous (-(inward a b)) (front F (n*k) a b)
      (n*((a:ℤ)*k)) := by
    have hh := homogeneous_neg_iff.mpr
      (homogeneous_face (inward a b) (-((a:ℤ)*(n*k : ℕ))) F)
    rw [neg_neg,Nat.cast_mul,mul_left_comm] at hh
    unfold front
    rw [Nat.cast_mul,mul_left_comm (a:ℤ)]
    exact hh
  obtain ⟨H,α,β,hnH,hw,hα,hβ,hP,hQ⟩ :=
    commonPower_of_jac_zero hn h.rp h.sp h.coprime hp.ne hq.ne (hf P r) (hf Q s) hj
  change front P (r*k) a b = C α * H^r at hP
  change front Q (s*k) a b = C β * H^s at hQ
  have hh : IsWeightedHomogeneous (inward a b) H (-((a:ℤ)*k)) := by
    simpa only [neg_neg] using homogeneous_neg_iff.mpr hw
  obtain ⟨y,hy⟩ := top_exists (axis 1) hnH
  have htop := h.first.front_height t.ap b
  rw [hP,Nat.cast_mul] at htop
  have he := mul_left_cancel₀ (Nat.cast_ne_zero.mpr h.rp.ne' : (r:ℤ) ≠ 0)
    (((hy.pow r).C_mul hα).unique htop)
  subst y
  refine ⟨H,hnH,hh,?_,hy,α,β,hα,hβ,hP,hQ⟩
  by_contra hnot
  obtain ⟨i,j,hm⟩ := (not_wide_iff hnH).mp hnot
  rcases t.wide with hwide | hwide
  · rw [hP] at hwide
    exact hwide.not_mono ((hm.pow _).C_mul hα)
  · rw [hQ] at hwide
    exact hwide.not_mono ((hm.pow _).C_mul hβ)

end J2
