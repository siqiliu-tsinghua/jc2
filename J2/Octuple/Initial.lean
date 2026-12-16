module

public import J2.Octuple.Next
public import J2.Poles.TripleFour
public import J2.Poles.ResidueCap
public import J2.Poles.DoubleBox

/-! # The first proper exterior face of a column with three eightfold centers -/

@[expose] public section
noncomputable section
namespace J2.Octuple
open Polynomial Residue Poles Eightfold Minors Hankel

variable {K : Type*} [Field K] {P Q G D U : Plane K} {f g : K[X]}
    {j k l m n : ℕ} {J z w : K} {μ : ℕ → K} {u a b c v : K} {T : ℕ → Plane K} {p q r : ℕ}

set_option maxHeartbeats 1000000 in
private theorem weights {i : ℕ} (hi : 0 < i) (hp : 0 < p) (hl : p < 8*i)
    (hu : i < 2*p) (hk : 0 < k) (hm : k < 9) (hs : p+k ≤ 9 ∨ p*k ≤ 9)
    (hd : 9*i-p ∣ (2*p-i)*k) : i = 1 ∧ p+k = 9 ∧ (p*k ≤ 9 → p = 1) := by
  have hw : p ≤ 9 := by have := Nat.le_mul_of_pos_right p hk; omega
  have ht : ∀ i : Fin 18, ∀ p : Fin 10, ∀ k : Fin 9,
      0 < i.val → 0 < p.val → p.val < 8*i.val → i.val < 2*p.val → 0 < k.val →
      (p.val+k.val ≤ 9 ∨ p.val*k.val ≤ 9) → 9*i.val-p.val ∣ (2*p.val-i.val)*k.val →
      i.val = 1 ∧ p.val+k.val = 9 ∧ (p.val*k.val ≤ 9 → p.val = 1) := by
    decide +kernel
  exact ht ⟨i,by omega⟩ ⟨p,by omega⟩ ⟨k,hm⟩ hi hp hl hu hk hs hd

variable [CharZero K] [IsAlgClosed K] {W : Weight}

theorem outside_orders (h : Poles.Data 2 3 3 2 27 4 P Q D f J) (s : Trio f z w u) :
    Guides P 6 Q 9 9 ∧ OuterOrders P 54 6 := by
  have hz := s.high z (by simp)
  exact h.outer_orders (z := z) (by decide) (by decide) (by decide) (by omega) (by omega)

/-- Up to the last integral face, any proper split is at slope 1/p.
Except on the diagonal the pole of order 54-6p lies at the origin. -/
theorem proper (h : Poles.Data 2 3 3 2 27 4 P Q D f J) (s : Trio f z w u)
    (hx : 0 < W 0) (hy : 0 < W 1) (hl : W 0 < 8*W 1) (hp : Level W P 54)
    (hn : ¬ ∃ x : K, PureRow W P 54 x) :
    ∃ (p : ℕ) (x : K), 0 < p ∧ p ≤ 7 ∧ W 0 = p*W 1 ∧
      (faceCol W (54*W 1) P).rootMultiplicity x + 6*p = 54 ∧ (x ≠ 0 → p = 1) := by
  have o := (outside_orders h s).2
  obtain ⟨i,p,k,d,x,hi,ht,hd,_,h₁,h₂,_,hr,hk,hm,hs,hdiv,he,hx'⟩ :=
    o.reduced_pole (W := 9) (c := 2) rfl h.equation h.jn rfl (by decide)
      hx hy (by norm_num; omega) hp hn
  have hp' : p < 8*i := by
    rw [h₁,h₂,← mul_assoc,mul_comm 8,mul_assoc] at hl
    exact_mod_cast lt_of_mul_lt_mul_left hl hd.le
  obtain ⟨rfl,hk',hz⟩ := weights hi ht hp' hr hk hm hs hdiv
  refine ⟨p,x,ht,by omega,?_,?_,fun hn => hz (hx' hn)⟩
  · rw [h₁,h₂]; simp [mul_comm]
  · norm_num at he
    omega

theorem above (h : Poles.Data 2 3 3 2 27 4 P Q D f J) (s : Trio f z w u)
    (hx : 0 < W 0) (hy : W 0 < W 1) (hp : Level W P 54) :
    ∃ x : K, PureRow W P 54 x := by
  by_contra hn
  obtain ⟨p,_,hpos,_,he,_⟩ := proper h s hx (by omega) (by omega) hp hn
  have := le_mul_of_one_le_left (show 0 ≤ W 1 by omega) (show (1:ℤ) ≤ p by omega)
  omega

theorem lower (h : Poles.Data 2 3 3 2 27 4 P Q D f J) (s : Trio f z w u)
    (hl : 1 ≤ l) (hu : l ≤ 4) (hp : Level (dir 1 l) P 54) :
    ∃ U V R, Poles.Data 2 3 3 2 27 4 U V R f J ∧ Level (dir 1 1) U 54 := by
  induction l,hl using Nat.le_induction generalizing P Q D with
  | base => exact ⟨P,Q,D,h,by simpa using hp⟩
  | succ r hr ih =>
    obtain ⟨x,hx⟩ := above h s (by simp) (by rw [dir_zero,dir_one]; omega) hp
    obtain ⟨hb,hf⟩ := hx.translate hp (by simp) (n := r+1) (by simp)
    have hs := h.shear (by omega) hu x
    refine ih hs (by omega) (advance hb hf (by decide) (by simp) rfl (by simp) ?_)
    intro a b ha hb h₁
    apply above hs s _ _ h₁
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      nlinarith

theorem beyond (h : Poles.Data 2 3 3 2 27 4 P Q D f J) (s : Trio f z w u)
    (hy : 0 < W 1) (hx : W 1 < W 0) (hl : W 0 < 8*W 1) (hp : Level W P 54)
    (hn : ¬ MonoRow W P 54) : Bound (axis 0) P 6 := by
  have o := (outside_orders h s).2
  have hn' : ¬ ∃ x : K, PureRow W P 54 x := by
    rintro ⟨x,c,hc,he⟩
    norm_num at he
    have hg := faceCol_gaps hy hx (54*W 1) P
    have hm : (faceCol W (54*W 1) P).rootMultiplicity x = 54 := by
      rw [he,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc)
        (pow_ne_zero _ (X_sub_C_ne_zero _))),rootMultiplicity_C,zero_add,
        rootMultiplicity_X_sub_C_pow]
    by_cases h₀ : x = 0
    · exact hn (zero_mono hp o.vertex (by omega) hy (h₀ ▸ hm))
    have := hg.order_bound h₀
    have hd := hp.faceCol_degree o.vertex (by omega) hy
    norm_num at hd this
    omega
  obtain ⟨p,x,ht,hu,he,hk,hz⟩ := proper h s (by omega) hy hl hp hn'
  have hz' : x = 0 := by
    by_contra h₀
    rw [hz h₀] at he
    simp at he
    omega
  subst x
  have hw (d : Exponent) : wt W d = W 1*wt (dir p 1) d := by
    rw [wt_pair W,wt_dir,he]
    ring
  have hh : (54:ℤ)*W 1 = W 1*54 := mul_comm _ _
  have hlev : Level (dir p 1) P 54 := by
    simpa [Level] using (show Bound W P (54*W 1) from hp).rescale hy hw hh
  rw [faceCol,rescale_face hy.ne' hw hh] at hk
  exact terminal h s o ht hu hk hlev rfl

theorem after_mono (h : Poles.Data 2 3 3 2 27 4 P Q D f J) (s : Trio f z w u)
    (hp : Level (dir 1 1) P 54) (hm : MonoRow (dir 1 1) P 54) :
    Bound (axis 0) P 6 := by
  have o := (outside_orders h s).2
  by_cases h₈ : Level (dir 8 1) P 54
  · exact o.cap (k := 8) (by decide) rfl h₈
  have hh := (hm.top (dir 8 1)).bound
  rw [wt_idx,Nat.cast_zero,zero_mul,zero_add] at hh
  obtain ⟨a,b,ha,hb,hl,d,hd,hlt⟩ := hp.next hh h₈
  let W := blend (dir 1 1) (dir 8 1) a b
  have hx : W 0 = a+b*8 := by simp [W,blend]
  have hy : W 1 = a+b := by simp [W,blend]
  rw [show a*(↑(54:ℕ)*dir 1 1 1)+b*(↑(54:ℕ)*dir 8 1 1) = ↑(54:ℕ)*W 1 by
    rw [hy]; simp; ring] at hl hd
  apply beyond h s (W := W) (by omega) (by omega) (by omega) hl
  intro hf
  rw [hf.eq hd,wt_idx,Nat.cast_zero,zero_mul,zero_add] at hlt
  exact lt_irrefl _ hlt

theorem horizontal (h : Poles.Data 2 3 3 2 27 4 P Q D f J) (s : Trio f z w u)
    (hp : Level (dir 1 1) P 54) :
    ∃ U V R, Poles.Data 2 3 3 2 27 4 U V R f J ∧ Bound (axis 0) U 6 := by
  by_cases hn : ∃ x : K, PureRow (dir 1 1) P 54 x
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨hb,hf⟩ := hx.translate hp (by decide) (n := 1) (by decide)
    have hs := h.shear (l := 1) (by decide) (by decide) x
    exact ⟨_,_,_,hs,after_mono hs s hb hf⟩
  obtain ⟨p,x,_,_,he,hk,_⟩ := proper h s (by decide) (by decide) (by decide) hp hn
  norm_num at he hk
  have hs := h.shear (l := 1) (by decide) (by decide) x
  refine ⟨_,_,_,hs,terminal (p := 1) (k := 48) hs s (outside_orders hs s).2
    (by decide) (by decide) rfl ?_ ?_⟩
  · exact hp.subst (bound_x K _) (bound_shiftY (n := 1) (by decide) x)
  have ht : (faceCol (dir 1 1) 54 P).rootMultiplicity x ≠ 0 := by omega
  have ho := OuterOrders.diagonal_shift hp (z := 0) x (by simpa using ht)
  norm_num at ho ⊢
  omega

theorem bounds (h : Poles.Data 2 3 3 2 27 4 P Q D f J) (s : Trio f z w u) :
    ∃ U V R, Poles.Data 2 3 3 2 27 4 U V R f J ∧ Bound (axis 0) U 6 ∧ Bound (axis 0) V 9 := by
  obtain ⟨_,_,_,h,hp⟩ := lower h s (l := 4) (by decide) (by decide) h.table.first
  obtain ⟨U,V,R,g,hu⟩ := horizontal h s hp
  obtain ⟨guide,o⟩ := outside_orders g s
  exact ⟨U,V,R,g,hu,guide.right (by decide) (by decide) o.vertex (by decide) hu g.table.monic.bound⟩

end J2.Octuple
