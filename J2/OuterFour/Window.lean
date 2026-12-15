module

public import J2.OuterFour.Variation

/-! # The two missing rows in the power difference rule out degree twenty-six -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K]
    {P Q R T U V W : Plane K} {J a b w z c d : K}
    {p q e g N A B F L : K[X]} {m n k i j : ℕ}

open GD

theorem coeff_one (P Q : Plane K) :
    coeffX (P*Q) 1 = border P*coeffX Q 1+coeffX P 1*border Q := by
  simp [coeffX_mul,Finset.sum_range_succ]

theorem coeff_cube (P : Plane K) :
    coeffX (P^3) 1 = 3*border P^2*coeffX P 1 := by
  simp only [pow_succ,pow_zero,one_mul,coeff_one,map_mul]; ring

theorem coeff_diff (P Q : Plane K) :
    coeffX (Q^3-P^4) 1 =
      3*(border Q)^2*coeffX Q 1-4*(border P)^3*coeffX P 1 := by
  rw [coeffX_sub,coeff_cube,pow_succ P,coeff_one,coeff_cube,map_pow]
  ring

theorem divide_two (h₀ : border P = 0) (h₁ : coeffX P 1 = 0) : x K^2 ∣ P := by
  obtain ⟨U,rfl⟩ := x_dvd h₀
  have hu : border U = 0 := by simpa using (coeffX_pad U 1 0).symm.trans (by simpa using h₁)
  rw [sq]
  exact mul_dvd_mul (dvd_refl _) (x_dvd hu)

variable [CharZero K]

theorem window (hp : border P = F^3) (hq : border Q = F^4)
    (hs : F.rootMultiplicity z = 1) (hd : 0 < F.natDegree)
    (h : localJac 6 8 P Q = MvPolynomial.C J*x K^9) : x K^2 ∣ Q^3-P^4 := by
  have ht := linear (P := P) (Q := Q) (by
    rw [h,mul_comm,← vertical_C,coeffX_x_vertical]; simp)
  have he := ht.vanish hp hq hs hd
  apply divide_two
  · rw [map_sub,map_pow,map_pow,hp,hq]; ring
  rw [coeff_diff,hp,hq]
  rw [det,hp,hq] at he
  linear_combination F^5*he

omit [CharZero K] in
theorem degree_window (hp : p.natDegree = 12) (hq : q.natDegree = 16)
    (he : e.natDegree ≤ 13)
    (h₀ : (q^3-p^4).natDegree ≤ 42) (h₁ : (3*q^2*g-4*p^3*e).natDegree ≤ 43) :
    (det p q e g).natDegree < 26 := by
  have hb : (q^2*det p q e g).natDegree ≤ 55 := by
    rw [show q^2*det p q e g = p*(3*q^2*g-4*p^3*e)-4*((q^3-p^4)*e) by unfold det; ring]
    apply (natDegree_sub_le ..).trans
    refine max_le (natDegree_mul_le.trans (by omega)) ?_
    rw [← map_ofNat C]
    exact (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (by omega))
  by_cases hn : det p q e g = 0
  · rw [hn,natDegree_zero]; decide
  rw [natDegree_mul (pow_ne_zero _ (ne_zero_of_natDegree_gt (by omega : 0 < q.natDegree))) hn,
    natDegree_pow,hq] at hb
  omega

omit [CharZero K] in
theorem read_degree (h : Bound (inward ↑(1:ℕ) ↑(3:ℕ)) P (-((↑(1:ℕ):ℤ)*m)))
    (hd : x K^n ∣ P) (hl : m+i ≤ 3*n+k) :
    (coeffX (focus 1 3 m P) i).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro l h'
  rw [coeffX_coeff]
  exact h.focus_zero hd (by omega)

omit [CharZero K] in
theorem read_gap (h : Bound (inward ↑(1:ℕ) ↑(3:ℕ)) P (-((↑(1:ℕ):ℤ)*m)))
    (hl : ∀ l : ℕ, m+i ≠ 3*l+j) :
    (coeffX (focus 1 3 m P) i).coeff j = 0 := by
  rw [coeffX_coeff,focus]
  by_contra hn
  obtain ⟨d,hd',he⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr hn)
  have hw := h d hd'
  rw [idx_eq_iff,wt_inward] at he
  rw [wt_inward] at hw
  apply hl (d 0)
  norm_num at hw he
  omega

abbrev angle (P : Plane K) (m : ℕ) := focus 1 3 m P

omit [CharZero K] in
theorem at_angle (h : Chart P Q 3 4 2 5 4) (t : Tie P Q 3 4 4 1 3) (hd : x K^2 ∣ Q^3-P^4) :
    let p := border (angle P 12)
    let q := border (angle Q 16)
    let e := coeffX (angle P 12) 1
    let g := coeffX (angle Q 16) 1
    e.natDegree ≤ 13 ∧ (det p q e g).natDegree < 26 ∧ X^2 ∣ det p q e g := by
  have hb : Bound (inward ↑(1:ℕ) ↑(3:ℕ)) (Q^3-P^4) (-((↑(1:ℕ):ℤ)*↑(48:ℕ))) := by
    exact (t.second.pow 3).sub (t.first.pow 4)
  have h₀ := read_degree hb (i := 0) (k := 42) hd (by decide)
  have h₁ := read_degree hb (i := 1) (k := 43) hd (by decide)
  have hh : focus 1 3 48 (Q^3-P^4) = angle Q 16^3-angle P 12^4 := by
    rw [show focus 1 3 48 (Q^3-P^4) = focus 1 3 48 (Q^3)-focus 1 3 48 (P^4)
      from map_sub (reindex _ _ _) _ _,t.second.focus_power 3,t.first.focus_power 4]
  rw [hh,coeffX_zero,map_sub,map_pow,map_pow] at h₀
  rw [hh,coeff_diff] at h₁
  have he := read_degree t.first (i := 1) (k := 13) (n := 0) (by simp) (by decide)
  refine ⟨he,degree_window (h.first.column_degree t.ap t.bp t.first)
    (h.second.column_degree t.ap t.bp t.second) he h₀ h₁,?_⟩
  have he₀ : X ∣ coeffX (angle P 12) 1 := X_dvd_iff.mpr (read_gap t.first (by intro l; omega))
  have hq₀ : X ∣ border (angle Q 16) := by
    rw [← coeffX_zero]; exact X_dvd_iff.mpr (read_gap t.second (by intro l; omega))
  have hg : X^2 ∣ coeffX (angle Q 16) 1 :=
    X_pow_dvd_iff.mpr (fun _ _ => read_gap t.second (by intro l; omega))
  exact dvd_sub (dvd_mul_of_dvd_right hg _) (by
    rw [sq]; exact mul_dvd_mul (dvd_mul_of_dvd_right he₀ _) hq₀)

theorem first_angle (h : Chart P Q 3 4 2 5 4) (t : Tie P Q 3 4 4 1 3)
    (hd : x K^2 ∣ Q^3-P^4)
    (hj : localJac 6 8 P Q = MvPolynomial.C J*x K^9) :
    let p := border (angle P 12)
    let e := coeffX (angle P 12) 1
    ∃ c : K, 13*C (3*J/2)*e = C c*X*(13*GD.radial p-12*p) := by
  have hs := inward_source t.first t.second hj
  norm_num only [Nat.cast_ofNat,Int.cast_ofNat,Int.toNat_of_nonneg] at hs
  change localJac 6 8 (angle P 12) (angle Q 16) =
      MvPolynomial.C ((3:K)*J)*x K^0 at hs
  have hl := linear (P := angle P 12) (Q := angle Q 16) (by
    rw [hs,mul_comm,← vertical_C,coeffX_x_vertical]; simp)
  obtain ⟨he,hn,hv⟩ := at_angle h t hd
  apply hl.terminal (h.first.column_degree t.ap t.bp t.first) he _ hn hv
  have ha := t.end_eqn (D := 2) (d := 2) hj (by decide) (by decide) (by decide)
  norm_num at ha
  exact ha

end J2.OuterFour
