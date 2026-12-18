module

public import J2.Five357.Rows
public import J2.Five357.Angle

/-! # Normalization of the corner and homogeneous dilations of the lower layers -/

@[expose] public section
noncomputable section
namespace J2.Five357
open Fold

variable {K : Type*} [Field K] {T : Board K}

theorem Rows.width (h : Rows T) (i : ℕ) (hi : 2 < i) : T 0 i 0 = 0 := by
  by_contra hn
  have he := of_decide_eq_true (h.sparse _ _ _ (by decide) hn)
  omega

theorem Rows.height (h : Rows T) (i : ℕ) (hi : 5 < i) : T 1 i 0 = 0 := by
  by_contra hn
  have he := of_decide_eq_true (h.sparse _ _ _ (by decide) hn)
  omega

theorem Rows.corner_eq (h : Rows T) : T 2 7 0 = -(T 0 2 0*T 1 5 0) := by
  rw [h.jac _ _ (by decide),Fold.row,Finset.sum_eq_single 2]
  · norm_num [coeffs,wtJac]
  · intro i _ hi
    rcases le_or_gt i 2 with hi'|hi'
    · simp [h.height (7-i) (by omega)]
    · simp [h.width i hi']
  · simp

theorem Actual.angle (h : Actual T) (hl : T 0 0 0 = 1) (hr : T 1 0 0 = 1) :
    Angle (T 0) (T 1) := by
  refine ⟨⟨hl,hr,?_⟩,h.width,h.height,?_⟩
  · intro k hk
    have he : T 2 k 0 = 0 := by
      by_contra hn
      have hh := of_decide_eq_true (h.sparse _ _ _ (by decide) hn)
      omega
    rw [← he,h.jac _ _ (by decide)]
    simp only [Fold.row,Nat.zero_add,Finset.sum_range_one,Nat.sub_zero,coeffs,jacWeight,wtJac]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  · intro he
    exact h.top (by rw [h.corner_eq,he,zero_mul,neg_zero])

def stretch (a b c d : K) (T : Board K) : Board K :=
  fun r => scale (if r = 0 then a else if r = 1 then c else a*c) b d (T r)

theorem Rows.stretch (h : Rows T) (a b c d : K) : Rows (Five357.stretch a b c d T) := by
  refine ⟨fun r k m hm ht => h.sparse r k m hm (by intro he; simp [Five357.stretch,scale,he] at ht),
    fun k m hm => ?_,?_,?_⟩
  · change T 2 k m*(a*c)*b^k*d^m = Fold.row (scale a b d (T 0)) (scale c b d (T 1)) _ k m
    rw [scaled,h.jac k m hm]
    ring
  · simp [Five357.stretch,scale]
    linear_combination a^2*c*b^8*d^4*h.link
  · simp [Five357.stretch,scale]
    linear_combination a^2*c^2*b^12*d^8*h.square

theorem Actual.stretch (h : Actual T) {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Actual (Five357.stretch a b c 1 T) := by
  refine ⟨h.toRows.stretch _ _ _ _,?_,?_,?_,?_⟩
  all_goals simp [Five357.stretch,scale,h.left,h.right,h.top,h.last,ha,hb,hc]

theorem Actual.normalize [CharZero K] (h : Actual T) :
    ∃ U : Board K, Actual U ∧ U 0 0 0 = 1 ∧ U 1 0 0 = 1 ∧ U 0 1 0 = 1 := by
  let V := Five357.stretch (T 0 0 0)⁻¹ 1 (T 1 0 0)⁻¹ 1 T
  have hv : Actual V := h.stretch (inv_ne_zero h.left) one_ne_zero (inv_ne_zero h.right)
  have hl : V 0 0 0 = 1 := by simp [V,Five357.stretch,scale,h.left]
  have hr : V 1 0 0 = 1 := by simp [V,Five357.stretch,scale,h.right]
  have hn := (hv.angle hl hr).nonzero
  exact ⟨_,hv.stretch one_ne_zero (inv_ne_zero hn) one_ne_zero,
    by simp [Five357.stretch,scale,hl],by simp [Five357.stretch,scale,hr],
    by simp [Five357.stretch,scale,hn]⟩

end J2.Five357
