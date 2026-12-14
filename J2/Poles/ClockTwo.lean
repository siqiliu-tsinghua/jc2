module

public import J2.Poles.DoubleBox

/-! # Upper exterior faces for area exponent two -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R : Plane K}
    {E F m n r s D B γ l : ℕ} {w : Weight} {f : Polynomial K} {J z : K}

/-- Above the diagonal a proper root loses at least E units of multiplicity,
whereas the negative clock would require more than m-E. -/
theorem OuterOrders.pure_two (h : OuterOrders P m E) (hle : E < m) (hd : E ∣ m)
    (hj : localJac E F P Q = MvPolynomial.C J*x K^n) (hn : J ≠ 0)
    (hc : n+2 = E+F) (hx : 0 < w 0) (hy : w 0 < w 1) (hp : Level w P m) :
    ∃ a : K, PureRow w P m a := by
  have he := h.ep
  have h₀ : (m:ℤ)*w 0 < m*w 1 := mul_lt_mul_of_pos_left hy (by omega)
  have h₁ : w 0*(E:ℤ) < m*w 1 := (mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hle) hx).trans
    (by rwa [mul_comm (w 0)])
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have hf := ht.faceCol_ne hx.ne'
  have hdeg := hp.faceCol_degree h.vertex hx (hx.trans hy)
  by_contra hh
  obtain ⟨hu,a,ha,hdv⟩ := outer_pole hj hn hc h.vertex (by omega) (by omega)
    hx (hx.trans hy) h₁ hp hh
  let k := (faceCol w (m*w 1) P).rootMultiplicity a
  have hlt : k < m := lt_of_le_of_ne ((order_le_degree _ a).trans_eq hdeg)
    fun he => hh ⟨a,full_multiplicity hf hdeg he⟩
  have hm : E ≤ m-k := Nat.le_of_dvd (by omega) (Nat.dvd_sub hd
    (h.orders (hx.trans hy) hx.ne' h₁ ht a))
  have hv := Int.le_of_dvd (mul_pos (sub_pos.mpr hu) (Int.natCast_pos.mpr ha)) hdv
  have hw : (w 0*2-w 1)*k ≤ w 0*k :=
    mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
  have ht' := mul_le_mul_of_nonneg_left (show (k:ℤ)+E ≤ m by omega) hx.le
  apply lt_irrefl (0:ℤ)
  linear_combination hv + hw + ht' + h₀

namespace Data

variable (h : Data r s D 2 B γ P Q R f J)
include h

theorem guide_level (hd : D.Coprime 2) (hl : D < B) (hz : 0 < f.rootMultiplicity z)
    (hu : f.rootMultiplicity z < B) (hy : 0 < w 1) (hw : w 0*D < B*w 1)
    (hp : Level w P (r*B)) : Level w Q (s*B) := by
  obtain ⟨g,o⟩ := h.outer_orders (by decide) hd hl hz hu
  have hr : 0 < r := Nat.lt_trans (by decide) h.left
  have hq : Q ≠ 0 := fun hh => (h.monic.pow s).ne_zero (by rw [← h.second,hh,map_zero])
  obtain ⟨a,ha⟩ := top_exists w hq
  have he := g hy (show w 0*↑(r*D:ℕ) < ↑(r*B:ℕ)*w 1 by
    push_cast; linear_combination (r:ℤ)*hw) (top_of_mem hp o.vertex (by simp [wt_idx])) ha
  apply ha.bound.mono
  apply le_of_eq
  apply mul_left_cancel₀ (show (↑(r*D:ℕ):ℤ) ≠ 0 from Int.natCast_ne_zero.mpr o.ep.ne')
  push_cast at he ⊢
  linear_combination he

theorem lower_two (hd : D.Coprime 2) (hl : D < B) (hv : D ∣ B)
    (hz : 0 < f.rootMultiplicity z) (hu : f.rootMultiplicity z < B)
    (hj : 1 ≤ l) (hγ : l ≤ γ) (hp : Level (dir 1 l) P (r*B)) :
    ∃ U V W, Data r s D 2 B γ U V W f J ∧ Level (dir 1 1) U (r*B) := by
  induction l,hj using Nat.le_induction generalizing P Q R with
  | base => exact ⟨_,_,_,h,by simpa using hp⟩
  | succ j hj ih =>
    have pure {U V W : Plane K} {v : Weight} (g : Data r s D 2 B γ U V W f J)
        (hx : 0 < v 0) (hy : v 0 < v 1) (hb : Level v U (r*B)) :
        ∃ a : K, PureRow v U (r*B) a :=
      (g.outer_orders (by decide) hd hl hz hu).2.pure_two
        (Nat.mul_lt_mul_of_pos_left hl (Nat.lt_trans (by decide) g.left))
        (Nat.mul_dvd_mul_left _ hv) g.equation g.jn
        (by rw [Nat.sub_add_cancel g.bound,add_mul]) hx hy hb
    obtain ⟨a,ha⟩ := pure h (by simp) (by simp; omega) hp
    obtain ⟨hb,hf⟩ := ha.translate hp (by simp) (n := j+1) (by simp)
    have hs := h.shear (by omega) hγ a
    refine ih hs (by omega) (advance hb hf (Nat.mul_pos (by have := h.left; omega)
      (by omega)) (by simp) rfl (by simp) ?_)
    intro u t hu' ht hh
    apply pure hs _ _ hh
    · simp [blend]; omega
    simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
    have : (1:ℤ) ≤ j := by omega
    nlinarith

end Data

end J2.Poles
