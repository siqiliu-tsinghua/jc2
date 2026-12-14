module

public import J2.TwoFiftyTwo.Twenty.Moment
public import J2.Poles.TripleHeight
public import J2.Poles.Descent

/-! # Descent to the diagonal of the 48 by 72 column -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R : Plane K} {J z : K} {w : Weight}

theorem corner (g : Input P Q R z J) : idx 0 48 ∈ P.support := by
  apply MvPolynomial.mem_support_iff.mpr
  rw [← border_coeff,g.first,show 48 = ((X^20*(X+C z)^4)^2).natDegree by
    rw [natDegree_pow,g.degree],coeff_natDegree,(g.monic.pow 2).leadingCoeff]
  exact one_ne_zero

theorem equation (g : Input P Q R z J) :
    localJac 24 36 P Q = MvPolynomial.C J*x K^58 := g.equation

variable [CharZero K] [IsAlgClosed K]

theorem guide (g : Input P Q R z J) (hz : z ≠ 0) :
    Guides P 24 Q 36 36 ∧
    ∀ ⦃w : Weight⦄, 0 < w 0 → 0 < w 1 → w 0 < 2*w 1 → Level w P 48 →
      ∀ a : K, 12 ∣ (faceCol w (↑(48:ℕ)*w 1) P).rootMultiplicity a := by
  have hn := (g.monic.pow 2).ne_zero
  have h₀ : ((X^20*(X+C z)^4)^2).rootMultiplicity 0 = 40 := by
    rw [order_pow g.monic.ne_zero,rootMultiplicity_mul g.monic.ne_zero,order_pow X_ne_zero,
      row_order_zero,natTrailingDegree_X,rootMultiplicity_eq_zero (by simp [IsRoot,hz])]
  have hd : ((X^20*(X+C z)^4)^2).natDegree = 48 := by rw [natDegree_pow,g.degree]
  have ht : Tall P 24 2 ((X^20*(X+C z)^4)^2) :=
    ⟨by decide,by decide,layer_border g.first hn _,not_full_of_order hn (z := 0)
      (by omega) (by omega),by rw [hd]; decide⟩
  obtain ⟨hg,ho⟩ := ht.outer (layer_border g.second (g.monic.pow 3).ne_zero _)
    g.jn (by decide) (equation g)
  refine ⟨hg,?_⟩
  intro w hx hy hw h a
  have hh := (ho hy hx.ne' (by omega) (top_of_mem h (corner g) (by simp [wt_idx])) a).2
  omega

theorem before (g : Input P Q R z J) (hz : z ≠ 0) (hx : 0 < w 0)
    (hy : w 0 < w 1) (hq : Level w P 48) : ∃ a : K, PureRow w P 48 a := by
  by_contra h
  have hd : w 0*↑(24:ℕ) < ↑(48:ℕ)*w 1 := by omega
  obtain ⟨hu,a,ha,hdiv⟩ := outer_pole (m := 48) (E := 24) (F := 36) (c := 2) (equation g)
    g.jn rfl (corner g) (by decide) (by decide) hx (hx.trans hy) hd hq h
  let f := faceCol w (↑(48:ℕ)*w 1) P
  have hf : f ≠ 0 := (top_of_mem hq (corner g) (by simp [wt_idx])).faceCol_ne hx.ne'
  have hdeg : f.natDegree = 48 := hq.faceCol_degree (corner g) hx (hx.trans hy)
  have hk : 24 < f.rootMultiplicity a := by
    by_contra! hle
    have hh := Int.le_of_dvd (mul_pos (sub_pos.mpr hu) (Int.natCast_pos.mpr ha)) hdiv
    have ht := mul_le_mul_of_nonneg_left (show (f.rootMultiplicity a:ℤ) ≤ 24 by omega)
      (sub_pos.mpr hu).le
    unfold f at ht
    omega
  have hgap : Gaps 2 f := nonintegral_gap (by
    rintro ⟨r,hr⟩
    have h₁ : 1 < r := lt_of_mul_lt_mul_left (by rw [mul_one,← hr]; exact hy) hx.le
    have := mul_le_mul_of_nonneg_left (show 2 ≤ r by omega) hx.le
    omega)
  by_cases he : a = 0
  · subst a
    have hl : f.rootMultiplicity 0 < f.natDegree :=
      lt_of_le_of_ne (order_le_degree f 0)
        (fun he => h ⟨0,full_multiplicity hf hdeg (he.trans hdeg)⟩)
    obtain ⟨a,_,hp,hm⟩ := hgap.order_at_zero hf hl
    have ht := Nat.le_of_dvd hp ((guide g hz).2 hx (hx.trans hy) (by omega) hq a)
    omega
  have := hgap.order_bound he
  omega

theorem diagonal (g : Input P Q R z J) (hz : z ≠ 0) {l : ℕ}
    (hl : 1 ≤ l) (hu : l ≤ 4) (hq : Level (dir 1 l) P 48) :
    ∃ U V W, Input U V W z J ∧ Level (dir 1 1) U 48 ∧ Level (dir 1 1) V 72 := by
  induction l,hl using Nat.le_induction generalizing Q P R with
  | base =>
    have h : Level (dir 1 1) P 48 := by simpa using hq
    have hn : Q ≠ 0 := fun he => (g.monic.pow 3).ne_zero (by rw [← g.second,he,map_zero])
    obtain ⟨t,ht⟩ := top_exists (dir 1 1) hn
    have he := (guide g hz).1 (by decide) (by decide)
      (top_of_mem h (corner g) (by simp [wt_idx])) ht
    norm_num at he
    exact ⟨_,_,_,g,h,ht.bound.mono (by simp; omega)⟩
  | succ r hr ih =>
    obtain ⟨a,ha⟩ := before g hz (by simp) (by rw [dir_zero,dir_one]; omega) hq
    obtain ⟨hb,hf⟩ := ha.translate hq (by simp) (n := r+1) (by simp)
    have hs := g.shear (by omega) hu a
    refine ih hs (by omega) (advance hb hf (by decide) (by simp) rfl (by simp) ?_)
    intro u t hu' ht h
    apply before hs hz _ _ h
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      have hr' : (1:ℤ) ≤ r := by omega
      nlinarith

end J2.TwoFiftyTwo.Twenty
