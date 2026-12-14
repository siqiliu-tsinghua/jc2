module

public import J2.Poles.TripleFourLevel
public import J2.Poles.Face

/-! # The tenfold order condition on nonmonic exterior faces -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {f : Polynomial K} {J z : K} {w : Weight}
    {k l i j m n : ℕ} {L : ℤ}

/-- A normalized local column with a leading row of degree ten. -/
structure OuterFifteen (P Q : Plane K) (f : Polynomial K) (J : K) : Prop
    extends Face 2 3 5 4 15 P Q f J where
  zero : f.rootMultiplicity 0 = 1
  height : Bound (axis 1) P 30
  leading : (slice P 30).natDegree = 10

namespace OuterFifteen

omit [CharZero K] [IsAlgClosed K] in
theorem shear (h : OuterFifteen P Q f J) (hl : 0 < l) (z : K) :
    OuterFifteen (subst (x K) (shiftY l z) P) (subst (x K) (shiftY l z) Q) f J := by
  have he : shiftY l z = y K+along (C z*X^l) := by simp [shiftY]
  rw [he]
  exact ⟨h.toFace.move (by simp [hl.ne']),h.zero,h.height.translateY _,
    (congrArg natDegree (h.height.translateY_top _)).trans h.leading⟩

omit [CharZero K] [IsAlgClosed K] in
theorem vertex (h : OuterFifteen P Q f J) : idx 10 30 ∈ P.support := by
  apply MvPolynomial.mem_support_iff.mpr
  change entry P 10 30 ≠ 0
  rw [← slice_coeff,← h.leading,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (by intro he; have := h.leading; simp [he] at this)

theorem orders (h : OuterFifteen P Q f J) (hy : 0 < w 1) (hx : 0 < w 0)
    (hl : w 0*10 < L) (ht : Top w P L) (a : K) :
    10 ∣ (faceCol w L P).rootMultiplicity a := by
  have hn := pow_ne_zero 2 h.monic.ne_zero
  have hv : Tall P 10 4 (f^2) := by
    refine ⟨by decide,by decide,layer_border h.first hn _,not_full_of_order hn (z := 0) ?_ ?_,?_⟩
    · rw [order_pow h.monic.ne_zero,h.zero]; decide
    · rw [order_pow h.monic.ne_zero,natDegree_pow,h.degree,h.zero]; decide
    · rw [natDegree_pow,h.degree]; decide
  have hj : localJac 10 15 P Q = MvPolynomial.C J*x K^21 := h.equation
  obtain ⟨_,ho⟩ := hv.outer (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) 15)
    h.jn (by decide) hj
  obtain ⟨h₁,h₂⟩ := ho hy hx.ne' hl ht a
  omega

private theorem allowed {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hu : a < 4*b)
    (hn : n ∈ [10,20,30]) (hk : k ∈ [10,20]) (hl : k < n)
    (hs : b*10+k ≤ n ∨ b*k ≤ n)
    (hd : (30-n)*b+n*a ∣ (4*b-a)*k) : a = b := by
  have hb' : b ≤ 3 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk hn
    rcases hk with rfl|rfl <;> omega
  have h : ∀ a : Fin 12, ∀ b : Fin 4, ∀ n ∈ [10,20,30], ∀ k ∈ [10,20],
      0 < a.val → 0 < b.val → a.val < 4*b.val → k < n →
      (b.val*10+k ≤ n ∨ b.val*k ≤ n) →
      (30-n)*b.val+n*a.val ∣ (4*b.val-a.val)*k → a.val = b.val := by
    decide +kernel
  exact h ⟨a,by omega⟩ ⟨b,by omega⟩ n hn k hk ha hb hu hl hs hd

/-- A proper split above any of the three possible diagonal endpoints
can only have slope one. -/
theorem slope (h : OuterFifteen P Q f J) (hx : 0 < w 0) (hy : 0 < w 1)
    (ht : Top w P L) (hd : (faceCol w L P).natDegree = n)
    (hn : n ∈ [10,20,30]) (he : L = (40-(n:ℤ))*w 0+n*w 1)
    (hp : ∀ z, (faceCol w L P).rootMultiplicity z ≠ n) : w 0 = w 1 := by
  have hn' : 0 < n ∧ n ≤ 30 := by simp at hn; omega
  have hL : w 0*10 < L := by
    have := mul_nonneg (show (0:ℤ) ≤ 30-n by omega) hx.le
    have := mul_pos (Int.natCast_pos.mpr hn'.1) hy
    rw [he]; nlinarith
  have hl : (w 1-w 0*4)*(faceCol w L P).natDegree < L-w 0*10 := by
    rw [hd,he]
    have := mul_pos hx (Int.natCast_pos.mpr hn'.1)
    nlinarith
  have hj : localJac 10 15 P Q = MvPolynomial.C J*x K^21 := h.equation
  obtain ⟨hu,z,hz,hdv⟩ := outer_face_pole_of_bound hj h.jn (c := 4) rfl hx hL hl
    ht (by omega) (by rw [hd]; exact hp)
  obtain ⟨a,b,d,ha,hb,hd',hc,h₁,h₂⟩ := reduce_pair hy hx
  have ha' : a < 4*b := by
    rw [h₁,h₂,mul_assoc,mul_comm (b:ℤ)] at hu
    exact_mod_cast lt_of_mul_lt_mul_left hu hd'.le
  have hnz := ht.faceCol_ne hx.ne'
  let k := (faceCol w L P).rootMultiplicity z
  have hlk : k < n := lt_of_le_of_ne ((order_le_degree _ _).trans_eq hd) (hp z)
  have hk : k ∈ [10,20] := by
    have hd' : 10 ∣ k := h.orders hy hx hL ht z
    change 0 < k at hz
    simp; omega
  have hg := reduced_gaps (P := P) (A := L) hc hd' h₂ h₁
  have hs : b*10+k ≤ n ∨ b*k ≤ n := by
    by_cases hne : z = 0
    · subst z
      obtain ⟨a,_,h₃,h₄⟩ := hg.order_at_zero hnz (hlk.trans_eq hd.symm)
      have h₅ := Nat.mul_le_mul_left b (Nat.le_of_dvd h₃ (h.orders hy hx hL ht a))
      rw [hd] at h₄
      unfold k
      left; omega
    exact .inr ((hg.order_bound hne).trans_eq hd)
  have hdiv : (30-n)*b+n*a ∣ (4*b-a)*k := by
    rw [← Int.natCast_dvd_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub hn'.2,Nat.cast_sub ha'.le,Nat.cast_mul]
    apply (mul_dvd_mul_iff_left hd'.ne').mp
    change L-w 0*10 ∣ (w 0*4-w 1)*(k:ℤ) at hdv
    rw [he,h₁,h₂] at hdv
    push_cast at hdv ⊢
    convert hdv using 1 <;> ring
  rw [h₂,h₁,allowed ha hb ha' hn hk hlk hs hdiv]

omit [CharZero K] [IsAlgClosed K] in
theorem corner (h : OuterFifteen P Q f J) (hx : 0 < w 0)
    (hp : CornerBound w P 10 30) :
    Top w P (wt w (idx 10 30)) ∧ (faceCol w (wt w (idx 10 30)) P).natDegree = 30 := by
  have ht := top_of_mem hp h.vertex rfl
  have hh := ht.faceCol_order hx.ne' h.vertex rfl
  obtain ⟨d,hd,_,he⟩ := ht.faceCol_term hx.ne'
  have hv := h.height _ hd
  rw [wt_axis] at hv
  rw [idx_right] at hh
  exact ⟨ht,by omega⟩

theorem pure (h : OuterFifteen P Q f J) (hx : 0 < w 0) (hy : w 0 < w 1)
    (hp : CornerBound w P 10 30) : ∃ z : K, PureCorner w P 10 30 z := by
  obtain ⟨ht,hd⟩ := h.corner hx hp
  by_contra hh
  apply hy.ne
  exact h.slope hx (hx.trans hy) ht hd (by decide)
    (by rw [wt_idx]; norm_num) (fun z hz =>
      hh ⟨z,full_multiplicity (ht.faceCol_ne hx.ne') hd hz⟩)

theorem cap (h : OuterFifteen P Q f J) (hp : CornerBound (dir 1 1) P 10 30)
    (hk : (faceCol (dir 1 1) 40 P).rootMultiplicity 0 = k)
    (hs : k ∈ [10,20,30]) : Bound (axis 0) P (↑(40-k:ℕ)) := by
  have hk' : 0 < k ∧ k ≤ 30 := by simp at hs; omega
  have ht : Top (dir 1 1) P ↑(40:ℕ) := by
    have ht := (h.corner (by decide) hp).1
    norm_num [wt_idx] at ht ⊢
    exact ht
  by_contra hh
  obtain ⟨v,L,hy,hx,hL,ht',hd,ho⟩ := next_from_diagonal ht hk (by omega : 40-k+k=40) hh
  have h₀ : ¬ v 0 ∣ v 1 := by
    intro hdv
    exact hx.not_ge (Int.le_of_dvd hy hdv)
  apply hx.ne'
  apply h.slope (hy.trans hx) hy ht' hd hs
  · rw [hL,Nat.cast_sub (by omega : k ≤ 40)]
    push_cast; ring
  intro z he
  by_cases hz : z = 0
  · subst z; omega
  have hg := (nonintegral_gap (P := P) (A := L) h₀).order_bound hz
  omega

theorem inner (h : OuterFifteen P Q f J) (hp : CornerBound (dir 1 1) P 10 30)
    (hk : (border (reindex (dir 1 1) 40 1 P)).rootMultiplicity z = k)
    (hk' : 0 < k) :
    k ∈ [10,20,30] ∧ Bound (inward 1 1) (center z (reindex (dir 1 1) 40 1 P)) (-(k:ℤ)) := by
  have hb : Bound (dir 1 1) P 40 := by simpa [CornerBound,wt_idx] using hp
  rw [hb.border_reindex] at hk
  change (faceCol (dir 1 1) 40 P).rootMultiplicity z = k at hk
  obtain ⟨ht,hd⟩ := h.corner (by decide) hp
  norm_num [wt_idx] at ht hd
  have hv := h.orders (by decide) (by decide) (by decide) ht z
  have hv' := (order_le_degree _ z).trans_eq hd
  have hs : k ∈ [10,20,30] := by simp; omega
  have ho : (faceCol (dir 1 1) 40 (subst (x K) (shiftY 1 z) P)).rootMultiplicity 0 = k := by
    have ht' : Level (dir 1 1) P 40 := by simpa [Level] using hb
    exact (OuterOrders.diagonal_shift (z := 0) ht' z
      (by rw [zero_add]; exact hk.trans_ne hk'.ne')).trans (by rw [zero_add]; exact hk)
  have h₁ := (h.shear (by decide : 0 < 1) z).cap
    (hp.subst (bound_x _ _) (bound_shiftY (by decide) _)) ho hs
  refine ⟨hs,?_⟩
  rw [← reindex_shear (l := 1) (by decide)]
  exact inward_of_cap (k := 40-k) (m := 40) h₁ (by omega)

end OuterFifteen

end J2.Poles
