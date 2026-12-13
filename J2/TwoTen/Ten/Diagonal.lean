module

public import J2.TwoTen.Ten.Local
public import J2.Poles.TripleHeight
public import J2.Poles.Descent

/-! # Reaching the diagonal of the 36 by 60 column -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Ten
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R : Plane K} {J z : K} {w : Weight}

theorem corner (g : Input P Q R z J) : idx 0 60 ∈ Q.support := by
  apply MvPolynomial.mem_support_iff.mpr
  rw [← border_coeff,g.second,show 60 = ((X^10*(X+C z)^2)^5).natDegree by
    rw [natDegree_pow,g.degree],coeff_natDegree,(g.monic.pow 5).leadingCoeff]
  exact one_ne_zero

theorem swapped (g : Input P Q R z J) :
    localJac 30 18 Q P = MvPolynomial.C (-J)*x K^46 := by
  have hh : localJac 18 30 P Q = MvPolynomial.C J*x K^46 := g.equation
  rw [map_neg,neg_mul,← hh]
  unfold localJac
  ring

variable [CharZero K] [IsAlgClosed K]

theorem guide (g : Input P Q R z J) (hz : z ≠ 0) :
    Guides Q 30 P 18 18 ∧
    ∀ ⦃w : Weight⦄, 0 < w 0 → 0 < w 1 → w 0 < 2*w 1 → Level w Q 60 →
      ∀ a : K, 15 ∣ (faceCol w (↑(60:ℕ)*w 1) Q).rootMultiplicity a := by
  have hn := (g.monic.pow 5).ne_zero
  have h₀ : ((X^10*(X+C z)^2)^5).rootMultiplicity 0 = 50 := by
    rw [order_pow g.monic.ne_zero,rootMultiplicity_mul g.monic.ne_zero,order_pow X_ne_zero,
      row_order_zero,natTrailingDegree_X,rootMultiplicity_eq_zero (by simp [IsRoot,hz])]
  have hd : ((X^10*(X+C z)^2)^5).natDegree = 60 := by rw [natDegree_pow,g.degree]
  have ht : Tall Q 30 2 ((X^10*(X+C z)^2)^5) :=
    ⟨by decide,by decide,layer_border g.second hn _,not_full_of_order hn (z := 0)
      (by omega) (by omega),by rw [hd]; decide⟩
  obtain ⟨hg,ho⟩ := ht.outer (layer_border g.first (g.monic.pow 3).ne_zero _)
    (neg_ne_zero.mpr g.jn) (by decide) (swapped g)
  refine ⟨hg,?_⟩
  intro w hx hy hw h a
  have hh := (ho hy hx.ne' (by omega) (top_of_mem h (corner g) (by simp [wt_idx])) a).2
  omega

theorem before (g : Input P Q R z J) (hz : z ≠ 0) (hx : 0 < w 0)
    (hy : w 0 < w 1) (hq : Level w Q 60) : ∃ a : K, PureRow w Q 60 a := by
  by_contra h
  have hd : w 0*↑(30:ℕ) < ↑(60:ℕ)*w 1 := by omega
  obtain ⟨hu,a,ha,hdiv⟩ := outer_pole (m := 60) (E := 30) (F := 18) (c := 2) (swapped g)
    (neg_ne_zero.mpr g.jn) rfl (corner g) (by decide) (by decide) hx (hx.trans hy) hd hq h
  let f := faceCol w (↑(60:ℕ)*w 1) Q
  have hf : f ≠ 0 := (top_of_mem hq (corner g) (by simp [wt_idx])).faceCol_ne hx.ne'
  have hdeg : f.natDegree = 60 := hq.faceCol_degree (corner g) hx (hx.trans hy)
  have hk : 30 < f.rootMultiplicity a := by
    by_contra! hle
    have hh := Int.le_of_dvd (mul_pos (sub_pos.mpr hu) (Int.natCast_pos.mpr ha)) hdiv
    have ht := mul_le_mul_of_nonneg_left (show (f.rootMultiplicity a:ℤ) ≤ 30 by omega)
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
    (hl : 1 ≤ l) (hu : l ≤ 4) (hq : Level (dir 1 l) Q 60) :
    ∃ U V W, Input U V W z J ∧ Level (dir 1 1) U 36 ∧ Level (dir 1 1) V 60 := by
  induction l,hl using Nat.le_induction generalizing P Q R with
  | base =>
    have h : Level (dir 1 1) Q 60 := by simpa using hq
    have hn : P ≠ 0 := fun he => (g.monic.pow 3).ne_zero (by rw [← g.first,he,map_zero])
    obtain ⟨t,ht⟩ := top_exists (dir 1 1) hn
    have he := (guide g hz).1 (by decide) (by decide)
      (top_of_mem h (corner g) (by simp [wt_idx])) ht
    norm_num at he
    exact ⟨_,_,_,g,ht.bound.mono (by simp; omega),h⟩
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

end J2.TwoTen.Ten
