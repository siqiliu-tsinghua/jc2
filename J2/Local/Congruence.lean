module

public import J2.Local.Descent
public import J2.Local.Turn

/-! # Keeping degree congruences through the outer translations -/

@[expose] public section
noncomputable section
open MvPolynomial
open scoped Pointwise
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {v m n l : ℕ} {z : K}

/-- Every total degree is in the given residue class. -/
def Congruent (P : Plane K) (v m : ℕ) : Prop :=
  ∀ d ∈ P.support, d 0+d 1 ≡ m [MOD v]

theorem congruent_C (c : K) (v : ℕ) : Congruent (C c) v 0 := by
  classical
  intro d hd
  by_cases hc : c = 0
  · simp [hc] at hd
  · rw [support_C c,ite_eq_right hc,Finset.mem_singleton] at hd
    simp [hd,Nat.ModEq]

theorem congruent_X (K : Type*) [Field K] (v : ℕ) (i : Fin 2) :
    Congruent (X i : Plane K) v 1 := by
  intro d hd
  rw [support_X,Finset.mem_singleton] at hd
  subst d
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl|rfl <;> simp [Nat.ModEq]

theorem Congruent.mul (hp : Congruent P v m) (hq : Congruent Q v n) :
    Congruent (P*Q) v (m+n) := by
  intro d hd
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [Finsupp.add_apply,Finsupp.add_apply,add_add_add_comm]
  exact (hp a ha).add (hq b hb)

theorem Congruent.pow (hp : Congruent P v m) (n : ℕ) : Congruent (P^n) v (n*m) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_mul]
    simpa using (congruent_C (1:K) v)
  | succ n ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul hp

theorem Congruent.shift (hp : Congruent P v m) (hl : z = 0 ∨ l ≡ 1 [MOD v]) :
    Congruent (subst (x K) (shiftY l z) P) v m := by
  have hx : Congruent (x K) v 1 := congruent_X _ _ _
  have hy : Congruent (shiftY l z) v 1 := by
    intro d hd
    unfold shiftY at hd
    rcases Finset.mem_union.mp (support_add hd) with hd|hd
    · exact congruent_X K v 1 _ hd
    · rcases hl with rfl|hl
      · simp at hd
      · have he := ((congruent_C z v).mul (hx.pow l)) d hd
        rw [zero_add,mul_one] at he
        exact he.trans hl
  intro d hd
  rw [P.as_sum,map_sum] at hd
  obtain ⟨a,ha,hd'⟩ := Finset.mem_biUnion.mp (support_sum hd)
  rw [monomial_pair,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y] at hd'
  have he := ((congruent_C (P.coeff a) v).mul ((hx.pow (a 0)).mul (hy.pow (a 1)))) d hd'
  rw [zero_add,mul_one,mul_one] at he
  exact he.trans (hp a ha)

theorem Congruent.turn (hp : Congruent P v m) (hb : Bound ordinary P m)
    {d : Exponent} (hd : d ∈ (J2.turn m P).support) : v ∣ d 1 := by
  obtain ⟨a,ha,rfl⟩ := turn_hit hd
  rw [idx_right,wt_ordinary,degree_pair]
  have he := hb _ ha
  rw [wt_ordinary,degree_pair] at he
  rw [show ((m:ℤ)-(↑(a 0+a 1 : ℕ):ℤ)).toNat = m-(a 0+a 1) by omega]
  exact (Nat.modEq_iff_dvd' (by omega : a 0+a 1 ≤ m)).mp (hp a ha)

theorem Congruent.pure_shift [CharZero K] (hp : Congruent P v m)
    (h : PureRow (dir 1 l) P m z) (hm : 0 < m) : z = 0 ∨ l ≡ 1 [MOD v] := by
  by_cases hz : z = 0
  · exact .inl hz
  obtain ⟨c,hc,he⟩ := h
  have hn := coeff_second_power hz hm hc
  rw [← he,faceCol] at hn
  obtain ⟨d,ht,hy⟩ := profile_hit (i := 1) hn
  obtain ⟨hd,hw⟩ := mem_face_iff.mp ht
  rw [wt_dir,dir_one,hy,Nat.cast_sub hm,Nat.cast_one,mul_one,sub_mul,one_mul] at hw
  have hr := hp d hd
  rw [show d 0 = l by omega,hy] at hr
  exact .inr (Nat.ModEq.add_right_cancel (Nat.ModEq.refl (m-1))
    (hr.trans (by rw [show 1+(m-1) = m by omega])))

end J2
