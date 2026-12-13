module

public import J2.Residue.Terminal

/-! # First slope at a residue pole, stopping when the exterior degree reaches zero -/

@[expose] public section
noncomputable section
namespace J2.Residue

variable {K : Type*} [Field K] {P Q B R : Plane K} {a b k N E : ℕ}

open Polynomial in
theorem Piece.starts (h : Piece P Q B R k N) (hk : 0 < k)
    (he : border B = X^k) (hn : 0 < N) : Starts P k := by
  obtain ⟨V,_,Z,_,hv,hp,_⟩ := h.at_zero he hk
  have hv' : border V ≠ 0 := fun he => hv (by rw [he,eval_zero])
  have ht : (border V).natTrailingDegree = 0 := by
    rw [← row_order_zero]
    exact rootMultiplicity_eq_zero hv
  rw [hp]
  constructor <;> rw [map_add,map_mul,map_mul,map_pow,border_x,zero_pow hn.ne',zero_mul,add_zero]
  · exact mul_ne_zero h.monic.border_ne hv'
  · rw [natTrailingDegree_mul h.monic.border_ne hv',ht,add_zero,he,natTrailingDegree_X_pow]

theorem weaken {u v : ℕ} (h : Bound (inward a b) P (-((a:ℤ)*k))) (hb : 0 < b)
    (ht : u*b ≤ v*a) : Bound (inward u v) P (-((u:ℤ)*k)) := by
  intro m hm
  have he := h m hm
  rw [wt_inward,neg_le_neg_iff] at he ⊢
  have h₁ : a*k ≤ b*m 0+a*m 1 := by exact_mod_cast he
  have h₂ : u*k ≤ v*m 0+u*m 1 := by
    have h₃ : a*(k-m 1) ≤ b*m 0 := by rw [Nat.mul_sub]; omega
    have h₄ : u*(k-m 1) ≤ v*m 0 := by
      apply Nat.le_of_mul_le_mul_left _ hb
      rw [← mul_assoc,mul_comm b u]
      refine (Nat.mul_le_mul_right _ ht).trans ?_
      rw [mul_assoc,mul_left_comm b v]
      exact Nat.mul_le_mul_left v h₃
    rw [Nat.mul_sub] at h₄
    omega
  exact_mod_cast h₂

theorem slope (h : Starts P k) (hk : 0 < k) (hE : 0 < E) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a*k ≤ b*E ∧ Bound (inward a b) P (-((a:ℤ)*k)) ∧
      (a*k < b*E → Nat.Coprime a b ∧ Wide (front P k a b)) := by
  by_cases hw : Bound (inward E k) P (-((E:ℤ)*k))
  · exact ⟨E,k,hE,hk,(mul_comm _ _).le,hw,fun hlt => ((mul_comm E k).not_lt hlt).elim⟩
  have hn : ¬Bound (-axis 1) P (-(k:ℤ)) := by
    intro hb
    apply hw
    intro d hd
    have ht := hb d hd
    rw [wt_neg,wt_axis,neg_le_neg_iff] at ht
    rw [wt_inward,neg_le_neg_iff]
    exact (mul_le_mul_of_nonneg_left ht (Int.natCast_nonneg E)).trans (by
      exact le_add_of_nonneg_left (by positivity))
  obtain ⟨u,v,hu,hv,ht,d,hd,hlt⟩ := h.horizontal.bound.next h.low.bound hn
  obtain ⟨a,b,c,ha,hb,hc,hcop,rfl,rfl⟩ := reduce_pair hv hu
  rw [blend_inward] at ht hd
  have he : ∀ m, wt (inward (c*a) (c*b)) m = c*wt (inward a b) m := by
    intro m; rw [wt_inward,wt_inward]; ring
  have he' : c*b*0+c*a*(-(k:ℤ)) = c*(-((a:ℤ)*k)) := by ring
  have hw' : Bound (inward a b) P (-((a:ℤ)*k)) := by
    intro m hm
    have hl := ht m hm
    rw [he,he'] at hl
    exact le_of_mul_le_mul_left hl hc
  have hh : a*k < b*E := by
    by_contra! hge
    apply hw
    exact weaken hw' hb (by rwa [mul_comm E,mul_comm k])
  refine ⟨a,b,ha,hb,hh.le,hw',fun _ => ⟨hcop,?_⟩⟩
  rw [rescale_face hc.ne' he he'] at hd
  by_contra hn'
  obtain ⟨i,j,hij⟩ := (not_wide_iff (h.top hw').ne).mp hn'
  rw [(hij.eq hd).trans (hij.eq h.base).symm,wt_neg,wt_axis,idx_right] at hlt
  exact lt_irrefl _ hlt

theorem integer_of_full [CharZero K] (h : Starts P k) (hk : 0 < k)
    (ha : 0 < a) (hb : 0 < b) (hc : Nat.Coprime a b) (hw : Wide (front P k a b))
    (hp : Bound (inward a b) P (-((a:ℤ)*k))) {z : K}
    (hz : (border (reindex (inward a b) (-((a:ℤ)*k)) 1 P)).rootMultiplicity z = k) :
    b = 1 := by
  rw [hp.border_reindex] at hz
  have hs : Split P P (front P k a b) 1 1 k a b := by
    refine ⟨hw.ne,homogeneous_face _ _ _,hw,h.front_height ha b,1,1,one_ne_zero,one_ne_zero,?_⟩
    simp
  exact hs.integer hb hc hk hz

end J2.Residue
