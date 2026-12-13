module

public import J2.Double.Normalize

/-! # Critical square / cube charts with full border -/

@[expose] public section
noncomputable section
namespace J2.Double

variable {K : Type*} [Field K] {P Q H : Plane K} {d m k t i j γ n : ℕ} {z p q J : K}
  {f : Polynomial K}

open Polynomial in
theorem reverse_mark (hf : f ≠ 0) (hd : f.natDegree = d) (hk : f.rootMultiplicity 0 = k)
    (hz : z ≠ 0) (ht : f.rootMultiplicity z = t) : Mark f.reverse (d-k) t := by
  rw [row_order_zero] at hk
  exact ⟨mt reverse_eq_zero.mp hf,by rw [reverse_natDegree,hd,hk],
    by rw [← coeff_zero_eq_eval_zero,coeff_zero_reverse]; exact leadingCoeff_ne_zero.mpr hf,
    z⁻¹,(order_reverse _ hz).trans ht⟩

open Polynomial in
theorem turned_power (h : Bound ordinary P (↑(n*d : ℕ))) (hp : p ≠ 0)
    (hd : f.natDegree = d) (hb : border P = C p*f^n) :
    border (turn (↑(n*d : ℕ)) P) = C p*f.reverse^n := by
  have he : (C p*f^n).natDegree = n*d := by rw [natDegree_C_mul hp,natDegree_pow,hd]
  rw [h.turn_border_eq,hb,← he,← reverse,reverse_mul_of_domain,reverse_C,reverse_pow]

theorem turn_pair {c : ℤ} (hγ : 0 < γ) (hn : f ≠ 0) (hd : f.natDegree = d)
    (hk : f.rootMultiplicity 0 = k) (hz : z ≠ 0) (ht : f.rootMultiplicity z = t)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (h : AxisData (2*d) (3*d) c i P Q (Polynomial.C p*f^2) (Polynomial.C q*f^3) J)
    (hj : c = j+2)
    (h₁ : Bound ordinary P (↑(2*d : ℕ))) (h₂ : Bound ordinary Q (↑(3*d : ℕ)))
    (hu : Level (dir 1 γ) (turn (↑(2*d : ℕ)) P) (2*(d-k)))
    (hv : Level (dir 1 γ) (turn (↑(3*d : ℕ)) Q) (3*(d-k))) :
    ∃ U V : Plane K, ∃ g : Polynomial K, ∃ κ : K, Pair d (d-k) γ i j t U V g κ := by
  apply normalize hγ (reverse_mark hn hd hk hz ht) hp hq (neg_ne_zero.mpr h.jn) hu hv
    (turned_power h₁ hp hd h.first) (turned_power h₂ hq hd h.second)
  have he := turn_source_pow (m := j) h₁ h₂ h.equation (by have := h.index; omega)
  push_cast at he
  exact he

theorem turn_level {E a b : ℤ} (hp : Bound ordinary P E) (hl : Bound (inward a b) P (-(a*n)))
    (hw : ∀ i j : ℕ, (i:ℤ)+j ≤ E → a*n ≤ b*i+a*j →
      i+(E-i-j)*γ ≤ m*γ) : Level (dir 1 γ) (turn E P) m := by
  intro v hv
  obtain ⟨u,hu,rfl⟩ := turn_hit hv
  have ht := hl u hu
  have he := hp u hu
  rw [wt_inward,neg_le_neg_iff] at ht
  rw [wt_dir,idx_left,idx_right,dir_one,mul_one,Int.toNat_of_nonneg (sub_nonneg.mpr he),
    wt_ordinary,degree_pair,Nat.cast_add,sub_add_eq_sub_sub]
  rw [wt_ordinary,degree_pair,Nat.cast_add] at he
  exact hw _ _ he ht

theorem weaken_seven (h : Bound (inward 7 3) P (-(7*(n:ℤ)))) :
    Bound (inward 2 1) P (-(2*(n:ℤ))) := by
  intro d hd
  have ht := h d hd
  rw [wt_inward] at ht ⊢
  omega

variable [CharZero K] [IsAlgClosed K]

theorem input75_two (h : Branch P Q H z 25 2 3 20 5 5 1 5 4 2) :
    ∃ U V : Plane K, ∃ f : Polynomial K, ∃ J : K, Pair 5 3 2 21 2 1 U V f J := by
  have ht : (col H).rootMultiplicity 0 = 1 := by
    obtain ⟨h₁,h₂⟩ := h.col_zero
    omega
  obtain ⟨U,V,p,q,J,hp,hq,h',t,hU⟩ := h.direct rfl (by decide) (by decide)
    (by decide : Nat.Coprime 7 3) (by decide) (by decide +kernel)
    (by norm_num; intro r h₁ h₂; omega)
  obtain ⟨W,Z,h'',hl,hl',hw,hz⟩ := h'.lower (by decide) hU
    (by intro n hn; rw [inward_zero,inward_one]; omega) (weaken_seven t.first) (weaken_seven t.second)
  obtain ⟨hn,hd,hk,hm⟩ := h.moved
  apply turn_pair (γ := 2) (k := 2) (j := 2) (by decide) hn hd hk
    (neg_ne_zero.mpr (pow_ne_zero 5 h.root_ne)) (hm.trans ht) hp hq h'' (by decide) hw hz
  · exact turn_level hw hl (by intro i j hi hj; norm_num at hi hj ⊢; omega)
  · exact turn_level hz hl' (by intro i j hi hj; norm_num at hi hj ⊢; omega)

theorem input75_three (h : Branch P Q H z 25 2 3 20 5 5 1 5 4 3) :
    ∃ U V : Plane K, ∃ f : Polynomial K, ∃ J : K, Pair 5 2 3 21 2 1 U V f J := by
  have ht : (col H).rootMultiplicity 0 = 1 := by
    obtain ⟨h₁,h₂⟩ := h.col_zero
    omega
  obtain ⟨U,V,p,q,J,hp,hq,h',t,hU⟩ := h.direct rfl (by decide) (by decide)
    (by decide : Nat.Coprime 3 2) (by decide) (by decide +kernel)
    (by norm_num; intro r h₁ h₂; omega)
  obtain ⟨W,Z,h'',hl,hl',hw,hz⟩ := h'.lower (by decide) hU
    (by intro n hn; rw [inward_zero,inward_one]; omega) t.first t.second
  obtain ⟨hn,hd,hk,hm⟩ := h.moved
  apply turn_pair (γ := 3) (k := 3) (j := 2) (by decide) hn hd hk
    (neg_ne_zero.mpr (pow_ne_zero 5 h.root_ne)) (hm.trans ht) hp hq h'' (by decide) hw hz
  · exact turn_level hw hl (by intro i j hi hj; norm_num at hi hj ⊢; omega)
  · exact turn_level hz hl' (by intro i j hi hj; norm_num at hi hj ⊢; omega)

end J2.Double
