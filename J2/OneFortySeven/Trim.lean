module

public import J2.OneFortySeven.Input
public import J2.Residue.Unpad

/-! # Removing the lower powers of the first component -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {d : K} {m n j s : ℕ}

theorem Rim.trim (hp : Rim m P d) (hq : Rim s Q d)
    (he : n+j*m = s) (a : K) : Rim s (Q-C a*(x K^n*P^j)) d := by
  have hh : (n:ℤ)+j*m = s := by exact_mod_cast he
  refine ⟨hq.width.sub (((((bound_x _ _).pow n).mul (hp.width.pow j)).C_mul a).mono
    (by simp; omega)),?_,fun hz => (hq.same hz).sub
      (((((bound_x _ _).pow n).mul ((hp.same hz).pow j)).C_mul a).mono
        (by rw [dir_zero]; linear_combination 2*hh))⟩
  rw [map_sub,map_mul,map_mul,map_pow,map_pow,
    show tilt d (C a) = C a by simp [tilt],show tilt d (x K) = x K by simp [tilt]]
  exact hq.other.sub (((((bound_x _ _).pow n).mul (hp.other.pow j)).C_mul a).mono (by simp; omega))

theorem trim_source {E F : ℤ} (he : n+j*E = F) (a : K) (P Q : Plane K) :
    localJac E F P (Q-C a*(x K^n*P^j)) = localJac E F P Q := by
  have hh : n = (F-j*E).toNat := by omega
  have hl : j*E ≤ F := by omega
  rw [localJac_sub,localJac_C_mul,hh,localJac_pad hl,localJac_pow,
    show localJac E E P P = 0 by unfold localJac; ring,
    mul_zero,mul_zero,mul_zero,sub_zero]

namespace OneFortySeven
open Residue

variable {f : Polynomial K} {J : K} {r : ℕ}

structure BoundedFrame (r : ℕ) (P Q : Plane K) (f : Polynomial K) (J d : K) : Prop
    extends Frame r P Q f J where
  left : Rim (r*3) P d
  right : Rim 21 Q d

namespace BoundedFrame
variable (h : BoundedFrame r P Q f J d)
include h

theorem subtract (hn : 0 < n) (he : n+j*(r*3) = 21) (a : K) :
    BoundedFrame r P (Q-C a*(x K^n*P^j)) f J d := by
  have hh : (n:ℤ)+j*(↑(r*3:ℕ)) = 21 := by exact_mod_cast he
  refine ⟨⟨h.which,h.fst,⟨h.snd.upper.sub ?_,h.snd.lower.sub ?_⟩,h.first,?_,h.degree,
    h.root,h.light,h.jn,by rw [trim_source hh,h.eqn]⟩,h.left,h.left.trim h.right he a⟩
  · apply ((((bound_x _ _).pow n).mul (h.fst.upper.pow j)).C_mul _).mono
    rw [dir_zero]
    push_cast at hh ⊢
    linarith
  · apply ((((bound_x _ _).pow n).mul (h.fst.lower.pow j)).C_mul _).mono
    simp only [inward,dir_zero]
    push_cast at hh ⊢
    linarith
  · simp [hn.ne',h.second]

theorem leading (j : ℕ) : entry (P^j) 0 (j*(r*(r+2))) ≠ 0 := by
  have hh := Double.Column.starts (P := P^j) (n := r*j)
    (by rw [map_pow,h.first,pow_mul]) h.nz h.root
  rw [show j*(r*(r+2)) = r*j*(r+2) by ring]
  exact mem_support_iff.mp hh.mem

theorem eliminate (hn : 0 < n) (he : n+j*(r*3) = 21) :
    ∃ V, BoundedFrame r P V f J d ∧ entry V n (j*(r*(r+2))) = 0 ∧
      ∀ i < n, ∀ l, entry V i l = entry Q i l := by
  let k := j*(r*(r+2))
  let a := entry Q n k / entry (P^j) 0 k
  refine ⟨_,h.subtract hn he a,?_,?_⟩
  · rw [entry_sub,entry_scale,show entry (x K^n*P^j) n (j*(r*(r+2))) = entry (P^j) 0 k by
      simpa only [zero_add] using entry_pad (P^j) 0 k n]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (h.leading j)).symm
  · intro i hi l
    rw [entry_sub,entry_scale,entry_x_pow_mul hi,mul_zero,sub_zero]

theorem trim_to (s : ℕ) :
    ∃ V, BoundedFrame r P V f J d ∧
    ∀ n j : ℕ, 0 < n → n < s → n+j*(r*3) = 21 → entry V n (j*(r*(r+2))) = 0 := by
  induction s with
  | zero => exact ⟨Q,h,fun n j _ hl => (Nat.not_lt_zero _ hl).elim⟩
  | succ s ih =>
    obtain ⟨V,hV,hz⟩ := ih
    by_cases hs : 0 < s ∧ ∃ j, s+j*(r*3) = 21
    · obtain ⟨hs,j,hj⟩ := hs
      obtain ⟨W,hW,he,hb⟩ := hV.eliminate hs hj
      refine ⟨W,hW,fun n i hn hl hi => ?_⟩
      rcases (Nat.le_of_lt_succ hl).eq_or_lt with rfl|hl
      · have hp := h.pos
        obtain rfl : i = j := Nat.eq_of_mul_eq_mul_right (by omega : 0 < r*3) (by omega)
        exact he
      · rw [hb _ hl,hz n i hn hl hi]
    · refine ⟨V,hV,fun n i hn hl hi => hz n i hn ?_ hi⟩
      exact lt_of_le_of_ne (Nat.le_of_lt_succ hl) (fun e => hs (e ▸ ⟨hn,i,hi⟩))

end BoundedFrame
end OneFortySeven
end J2
