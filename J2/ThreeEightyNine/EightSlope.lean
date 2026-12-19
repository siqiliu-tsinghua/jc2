module

public import J2.ThreeEightyNine.EightPair
public import J2.Poles.TripleFour

/-! # The first proper exterior slope over thirty-three is integral -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {z w u J : K} {f : K[X]} {p i k l n : ℕ} {W : Weight}

structure Board (P Q R : Plane K) (f : K[X]) (J : K) : Prop extends
    Poles.Data 2 3 3 2 33 4 P Q R f J where
  heavy : ∃ z, f.rootMultiplicity z = 8

namespace Board

theorem orders (h : Board P Q R f J) :
    Guides P 6 Q 9 9 ∧ OuterOrders P 66 6 := by
  obtain ⟨z,hz⟩ := h.heavy
  exact h.outer_orders (z := z) (by decide) (by decide) (by decide) (by omega) (by omega)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3500000 in
private theorem weights {i : ℕ} (hi : 0 < i) (hp : 0 < p) (hl : p < 10*i)
    (hu : i < 2*p) (hc : i.Coprime p) (hk : 0 < k) (hm : k < 11) (hs : p+k ≤ 11 ∨ p*k ≤ 11)
    (hd : 11*i-p ∣ (2*p-i)*k) : (i = 1 ∧ (p = 1 → k = 10) ∧
      (p ≠ 2 → p ≠ 4 → p ≠ 5 → p ≠ 8 → p+k = 11)) ∨ i = 3 ∧ p = 5 ∧ k = 4 := by
  have hw : p ≤ 11 := by have := Nat.le_mul_of_pos_right p hk; omega
  have ht : ∀ i : Fin 22, ∀ p : Fin 12, ∀ k : Fin 11,
      0 < i.val → 0 < p.val → p.val < 10*i.val → i.val < 2*p.val → Nat.gcd i.val p.val = 1 → 0 < k.val → k.val < 11 →
      (p.val+k.val ≤ 11 ∨ p.val*k.val ≤ 11) → 11*i.val-p.val ∣ (2*p.val-i.val)*k.val →
      (i.val = 1 ∧ (p.val = 1 → k.val = 10) ∧
      (p.val ≠ 2 → p.val ≠ 4 → p.val ≠ 5 → p.val ≠ 8 → p.val+k.val = 11)) ∨ i.val = 3 ∧ p.val = 5 ∧ k.val = 4 := by
    decide +kernel
  exact ht ⟨i,by omega⟩ ⟨p,by omega⟩ ⟨k,hm⟩ hi hp hl hu hc hk hm hs hd

private theorem nonintegral (h : Board P Q R f J) {d : ℤ} (hd : 0 < d)
    (h₁ : W 1 = d*↑(3:ℕ)) (h₂ : W 0 = d*↑(5:ℕ)) (hp : Level W P 66)
    (he : (faceCol W (66*W 1) P).rootMultiplicity 0 = 6*4) : False := by
  have ht := top_of_mem hp h.orders.2.vertex (by simp [wt_idx])
  have hn := ht.faceCol_ne (show W 0 ≠ 0 by omega)
  rw [row_order_zero] at he
  obtain ⟨u,hu,hu'⟩ := profile_hit (i := 1) (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hn)
  change u 1 = (faceCol W (66*W 1) P).natTrailingDegree at hu'
  have hw := (mem_face_iff.mp hu).2
  rw [wt_pair,h₁,h₂,hu',he] at hw
  have : (u 0 : ℤ)*5+24*3 = 66*3 := by
    apply mul_left_cancel₀ hd.ne'
    push_cast at hw
    linear_combination hw
  omega

theorem proper (h : Board P Q R f J)
    (hx : 0 < W 0) (hy : 0 < W 1) (hl : W 0 < 10*W 1) (hp : Level W P 66)
    (hn : ¬ ∃ x : K, PureRow W P 66 x) :
    ∃ (p k : ℕ) (x : K), 0 < p ∧ p ≤ 9 ∧ W 0 = p*W 1 ∧
      (faceCol W (66*W 1) P).rootMultiplicity x = 6*k ∧ (p = 1 → k = 10) ∧
      (x ≠ 0 → p*k ≤ 11) ∧ (p ≠ 2 → p ≠ 4 → p ≠ 5 → p ≠ 8 → p+k = 11) := by
  obtain ⟨i,p,k,d,x,hi,ht,hd,hco,h₁,h₂,_,hr,hk,hm,hs,hdiv,he,hx'⟩ :=
    h.orders.2.reduced_pole (W := 11) (c := 2) rfl h.equation h.jn rfl (by decide)
      hx hy (by norm_num; omega) hp hn
  have hp' : p < 10*i := by
    rw [h₁,h₂,← mul_assoc,mul_comm 10,mul_assoc] at hl
    exact_mod_cast lt_of_mul_lt_mul_left hl hd.le
  rcases weights hi ht hp' hr hco hk hm hs hdiv with ⟨rfl,hk',hz⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨p,k,x,ht,by omega,by rw [h₁,h₂]; simp [mul_comm],he,hk',hx',hz⟩
  have he' : x = 0 := by by_contra h₀; have := hx' h₀; omega
  subst x
  exact (h.nonintegral hd h₁ h₂ hp he).elim

theorem above (h : Board P Q R f J)
    (hx : 0 < W 0) (hy : W 0 < W 1) (hp : Level W P 66) :
    ∃ x : K, PureRow W P 66 x := by
  by_contra hn
  obtain ⟨p,_,_,hpos,_,he,_⟩ := proper h hx (by omega) (by omega) hp hn
  have := le_mul_of_one_le_left (show 0 ≤ W 1 by omega) (show (1:ℤ) ≤ p by omega)
  omega

theorem lower (h : Board P Q R f J)
    (hl : 1 ≤ l) (hu : l ≤ 4) (hp : Level (dir 1 l) P 66) :
    ∃ U V R, Board U V R f J ∧ Level (dir 1 1) U 66 := by
  induction l,hl using Nat.le_induction generalizing P Q R with
  | base => exact ⟨P,Q,R,h,by simpa using hp⟩
  | succ r hr ih =>
    obtain ⟨x,hx⟩ := above h (by simp) (by rw [dir_zero,dir_one]; omega) hp
    obtain ⟨hb,hf⟩ := hx.translate hp (by simp) (n := r+1) (by simp)
    have hs : Board _ _ _ f J := ⟨h.shear (by omega) hu x,h.heavy⟩
    refine ih hs (by omega) (advance hb hf (by decide) (by simp) rfl (by simp) ?_)
    intro a b ha hb h₁
    apply above hs _ _ h₁
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      nlinarith

end Board

end J2.ThreeEightyNine.Eights
