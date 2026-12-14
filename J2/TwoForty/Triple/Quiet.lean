module

public import J2.TwoForty.Triple.Interpolate
public import J2.TwoForty.Triple.Quotient
public import J2.Cover.Mirror
public import J2.Residue.Paired

/-! # Silence at the three clusters for small weighted powers -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open Residue Moment

variable {K : Type*} [Field K] {P Q L G : Plane K} {a J z α β o b v : K}
    {f g l : Polynomial K} {i p k m N : ℕ}

open Polynomial in
theorem base_order [CharZero K] {t : K} (ha : a ≠ 0) (hp : 0 < m)
    (hz : (base a).rootMultiplicity t = m) : m = 1 ∧ (t = 0 ∨ t = a ∨ t = -a) := by
  classical
  have ht : (base a).IsRoot t := (rootMultiplicity_pos (base_monic a).ne_zero).mp (hz ▸ hp)
  simp only [base,IsRoot,eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero,sub_eq_zero] at ht
  refine ⟨?_,by tauto⟩
  rw [← hz]
  rcases ht with (ht|ht)|ht <;> subst t
  · exact at_zero ha
  · rw [base,rootMultiplicity_mul (base_monic a).ne_zero,
      rootMultiplicity_eq_zero (p := X-C (-a)) (by simp [IsRoot,ha]),add_zero,
      rootMultiplicity_mul (monic_X.mul (monic_X_sub_C a)).ne_zero,
      rootMultiplicity_eq_zero (p := X) (by simp [IsRoot,ha]),zero_add,rootMultiplicity_X_sub_C]
    simp
  rw [base,rootMultiplicity_mul (base_monic a).ne_zero,
    rootMultiplicity_eq_zero (p := X*(X-C a)) (by simp [IsRoot,ha,sub_ne_zero.mpr (neg_ne_self.mpr ha)]),
    zero_add,rootMultiplicity_X_sub_C]
  simp

theorem reflected (hw : Value P Q m 512 i v) (hn : v ≠ 0) :
    ∃ u : K, u ≠ 0 ∧ Value (mirror P) (mirror Q) m 512 i u := by
  obtain ⟨B,R,h,he,rfl⟩ := hw
  refine ⟨_,?_,_,_,h.reflect (by decide),?_,rfl⟩
  · rw [reflect_entry]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hn
  rw [Residue.reflect,map_mul,border_C,mirror_border,he,Polynomial.pow_comp,Polynomial.X_comp,
    map_pow,map_neg,map_one,← mul_pow,neg_mul_neg,one_mul]

theorem Frame.even_p (h : Frame P Q a J f) : mirror P = P := by
  rw [h.left.parity.mirror,(show Even 12 by decide).neg_one_pow,map_one,one_mul]

theorem Frame.even_q (h : Frame P Q a J f) : mirror Q = Q := by
  rw [h.right.parity.mirror,(show Even 16 by decide).neg_one_pow,map_one,one_mul]

theorem Frame.positive (h : Frame P Q a J f) (t : Test G a)
    (hu : Value ((center (-a) P)^p) (L*((center (-a) G)^k*(center (-a) Q)^p)) m 512 i v)
    (hv : v ≠ 0) :
    ∃ L' u, u ≠ 0 ∧ Value ((center a P)^p) (L'*((center a G)^k*(center a Q)^p)) m 512 i u := by
  obtain ⟨u,hn,hw⟩ := reflected hu hv
  rw [map_pow,map_mul,map_mul,map_pow,map_pow,mirror_center,mirror_center,mirror_center,neg_neg,
    h.even_p,h.even_q,t.odd.odd (by decide),map_neg,neg_eq_neg_one_mul,mul_pow,
    mul_assoc,← mul_assoc (mirror L)] at hw
  exact ⟨_,u,hn,hw⟩

theorem Point.zero [CharZero K] [IsAlgClosed K] (h : Point P Q J f z α β)
    (t : Fits G z α β) (hp : 0 < p) (hm : p ≤ 3) (hk : k ≤ 3)
    (hi : i < 12*p+9+k) (hj : 2*i < 23*p+7+7*k)
    (hv : Value (P^p) (L*(G^k*Q^p)) (p*12) 512 i v) : v = 0 := by
  by_contra hn
  rw [← mul_assoc] at hv
  apply hj.not_ge
  rw [show 7*k = 2*k+5*k by omega]
  apply h.visible hp hm hk (by omega) hv hn _ _ hi
  · rw [map_mul,map_pow]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd t.low k) _
  obtain ⟨_,_,W,hw,_⟩ := t.lead
  rw [map_mul,map_pow,hw,mul_pow,← pow_mul,show 2*k+5*k = 7*k by omega]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

variable [CharZero K] [IsAlgClosed K]

theorem Frame.quiet (h : Frame P Q a J f) (t : Test G a)
    (ho : Point P Q J g o 0 b) (to' : Fits G o 0 b)
    (ha : Point (center a P) (center a Q) J l z α β) (ta : Fits (center a G) z α β)
    (hp : 0 < p) (hm : p ≤ 3) (hk : k ≤ 3)
    (hi : N ≤ 12*p+9+k) (hj : 2*N ≤ 23*p+8+7*k) :
    Quiet (P^p) (G^k*Q^p) (p*36) N := by
  intro L T hr i hi'
  have hw := whole (h.monicY.pow p) hr
    (show P^p ∣ L*(G^k*Q^p)-(L*(G^k*Q^p)-P^p*T) by rw [sub_sub_cancel]; exact dvd_mul_right _ _) 512
  by_contra hn
  obtain ⟨u,m,U,W,hm',_,hu,hw,hU,hW⟩ := hw.pole (by omega) (by omega : i < 512) hn
  rw [map_pow,h.left.first,order_pow (pow_ne_zero _ (base_monic a).ne_zero),
    order_pow (base_monic a).ne_zero] at hu
  have hmu : 0 < (base a).rootMultiplicity u := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero,mul_zero] at hu
    omega
  obtain ⟨he,hu'⟩ := base_order h.nz hmu rfl
  rw [he,mul_one] at hu
  subst m
  have hx : Value ((center u P)^p) (center u L*((center u G)^k*(center u Q)^p)) (p*12) 512 i
      (entry W i (p*12-1)) := by
    simp only [map_mul,map_pow] at hw
    exact ⟨U,W,hw,hU,rfl⟩
  have h₁ : i < 12*p+9+k := by omega
  have h₂ : 2*i < 23*p+7+7*k := by omega
  rcases hu' with hu|hu|hu <;> subst u
  · simp only [center,map_zero,add_zero,subst_id] at hx
    exact hW (ho.zero to' hp hm hk h₁ h₂ hx)
  · exact hW (ha.zero ta hp hm hk h₁ h₂ hx)
  obtain ⟨_,_,hn',hx'⟩ := h.positive t hx hW
  exact hn' (ha.zero ta hp hm hk h₁ h₂ hx')

theorem Frame.tests (h : Frame P Q a J f) (t : Test G a)
    (ho : Point P Q J g o 0 b) (to' : Fits G o 0 b)
    (ha : Point (center a P) (center a Q) J l z α β) (ta : Fits (center a G) z α β) :
    Tests P Q G := by
  have q := fun p k N => h.quiet (p := p) (k := k) (N := N) t ho to' ha ta
  constructor
  · simpa [pow_succ,mul_assoc] using q 1 0 15 (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa [pow_succ,mul_assoc] using q 1 1 19 (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa [pow_succ,mul_assoc] using q 1 2 22 (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa [pow_succ,mul_assoc] using q 1 3 24 (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa [pow_succ,mul_assoc] using q 2 0 27 (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa [pow_succ,mul_assoc] using q 2 1 30 (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa [pow_succ,mul_assoc] using q 2 2 34 (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa [pow_succ,mul_assoc] using q 2 3 36 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem Frame.fractions (h : Frame P Q a J f)
    (ho : Point P Q J g o 0 b) (ha : Point (center a P) (center a Q) J l z α β) :
    ∃ G R S c d e, Test G a ∧ Fits G o 0 b ∧ Fits (center a G) z α β ∧
      Fractions P Q G R S c d e := by
  obtain ⟨G,t,t₀,t₁⟩ := h.interpolate ho ha
  obtain ⟨R,S,c,d,e,hf⟩ := (h.tests t ho t₀ ha t₁).clear h.monicY h.first h.second
    t.bound (t.first.trans_ne (base_monic a).ne_zero)
  exact ⟨G,R,S,c,d,e,t,t₀,t₁,hf⟩

end J2.TwoForty.First
