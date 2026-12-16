module

public import J2.Poles.DoubleHeight
public import J2.Poles.ResidueCap
public import J2.Local.Diagonal

/-! # Descent to the diagonal at clock three for height twice the exterior degree -/

@[expose] public section
noncomputable section
namespace J2.DoubleRim
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q R : Plane K} {J z : K} {f : K[X]} {r s D B l γ m n E F : ℕ}
  {w : Weight}

/-- A proper exterior row has two equal blocks. At clock three its
slope would be at most four thirds, forcing at least three blocks. -/
theorem pure (h : OuterOrders P m E) (hm : m = 2*E)
    (hj : localJac E F P Q = MvPolynomial.C J*x K^n) (hn : J ≠ 0)
    (hc : n+3 = E+F) (hx : 0 < w 0) (hy : w 0 < w 1) (hp : Level w P m) :
    ∃ z : K, PureRow w P m z := by
  have he := h.ep
  have hd : w 0*E < m*w 1 := by
    rw [hm,Nat.cast_mul,Nat.cast_ofNat]
    linear_combination (E:ℤ)*hy + mul_pos (hx.trans hy) (Nat.cast_pos.mpr he : (0:ℤ) < E)
  by_contra hh
  obtain ⟨hu,a,ha,hdiv⟩ := outer_pole hj hn hc h.vertex (by omega) (by omega)
    hx (hx.trans hy) hd hp hh
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  let k := (faceCol w (m*w 1) P).rootMultiplicity a
  have hdeg := hp.faceCol_degree h.vertex hx (hx.trans hy)
  have hlt : k < m := lt_of_le_of_ne ((order_le_degree _ _).trans_eq hdeg)
    (fun hz => hh ⟨a,full_multiplicity (ht.faceCol_ne hx.ne') hdeg hz⟩)
  have hk : k ≤ E := by
    have h₀ := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
      (Nat.dvd_sub (hm ▸ dvd_mul_left E 2) (h.orders (hx.trans hy) hx.ne' hd ht a))
    omega
  have hv := Int.le_of_dvd (mul_pos (sub_pos.mpr hu) (Int.natCast_pos.mpr ha)) hdiv
  have hs : 3*w 1 ≤ 4*w 0 := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr he : (0:ℤ) < E)
    conv_lhs at hv => rw [hm,Nat.cast_mul,Nat.cast_ofNat]
    linear_combination hv +
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hk) (sub_nonneg.mpr hu.le)
  apply hh
  refine ⟨0,h.pure_of_gap hm hx (hx.trans hy) hd hp (no_half_gap ?_)⟩
  rintro ⟨k,hk⟩
  have : 2 < k := lt_of_mul_lt_mul_left (by omega) hx.le
  have : k < 3 := lt_of_mul_lt_mul_left (by omega) hx.le
  omega

/-- The exterior divisibility may also come from an extra common row
when the clock and exterior degree have a common factor. -/
def Exterior (r s D B γ : ℕ) (f : K[X]) (J : K) : Prop :=
  ∀ ⦃P Q R⦄, Data r s D 3 B γ P Q R f J →
    Guides P (↑(r*D:ℕ)) Q (↑(s*D:ℕ)) (↑(s*D:ℕ)) ∧ OuterOrders P (r*B) (r*D)

theorem lower_of_orders (h : Data r s D 3 B γ P Q R f J) (hb : B = 2*D)
    (ho : Exterior r s D B γ f J)
    (hj : 1 ≤ l) (hγ : l ≤ γ) (hp : Level (dir 1 l) P (r*B)) :
    ∃ U V W, Data r s D 3 B γ U V W f J ∧ Level (dir 1 1) U (r*B) := by
  have hr : 0 < r*B := Nat.mul_pos (by have := h.left; omega) (by have := h.dp; omega)
  have hm : r*B = 2*(r*D) := by rw [hb]; ring
  induction l,hj using Nat.le_induction generalizing P Q R with
  | base => exact ⟨_,_,_,h,by simpa using hp⟩
  | succ j hj ih =>
    have upper {U V W : Plane K} {v : Weight} (g : Data r s D 3 B γ U V W f J)
        (hx : 0 < v 0) (hy : v 0 < v 1) (hh : Level v U (r*B)) :
        ∃ a : K, PureRow v U (r*B) a :=
      pure (ho g).2 hm g.equation g.jn
        (by rw [Nat.sub_add_cancel g.bound,add_mul]) hx hy hh
    obtain ⟨a,ha⟩ := upper h (by simp) (by simp; omega) hp
    obtain ⟨h₁,h₂⟩ := ha.translate hp (by simp) (n := j+1) (by simp)
    have hs := h.shear (by omega) hγ a
    refine ih hs (by omega) (advance h₁ h₂ hr (by simp) rfl (by simp) ?_)
    intro u t hu' ht hh
    apply upper hs _ _ hh
    · simp [blend]; omega
    simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
    have : (1:ℤ) ≤ j := by omega
    nlinarith

/-- Both components have the two simultaneous width bounds. The
centres may coincide, in which case the doubled weight is available. -/
theorem rims_of_orders (h : Data r s D 3 B γ P Q R f J) (hb : B = 2*D)
    (ho : Exterior r s D B γ f J) (hγ : 1 ≤ γ) :
    ∃ U V W d, Data r s D 3 B γ U V W f J ∧ Level (dir 1 1) U (r*B) ∧
      Level (dir 1 1) V (s*B) ∧ Rim (r*D) U d ∧ Rim (s*D) V d := by
  obtain ⟨U,V,W,g,hp⟩ := lower_of_orders h hb ho hγ le_rfl h.table.first
  have hl : D < B := by have := h.dp; omega
  have hr : 0 < r := Nat.lt_trans (by decide) h.left
  have hs := hr.trans h.right
  have hm : r*B = 2*(r*D) := by rw [hb]; ring
  have hn := Nat.mul_pos hr h.dp
  have ht (b : K) : Data r s D 3 B γ (tilt b U) (tilt b V) (tilt b W) f J :=
    g.shear (by decide) hγ b
  have h₁ (b : K) := ho (ht b)
  have h₂ (b : K) : Level (dir 1 1) (tilt b U) (r*B) := hp.tilt (by decide) b
  have h₃ (b : K) : Top (dir 1 1) (tilt b U) (↑(r*B:ℕ)) :=
    top_of_mem (by simpa [Level] using h₂ b) (h₁ b).2.vertex (by simp [wt_idx])
  have h₄ (b : K) : tilt b V ≠ 0 := fun he => (h.monic.pow s).ne_zero
    (by rw [← (ht b).second,he,map_zero])
  have h₅ : (faceCol (dir 1 1) (↑(r*B:ℕ)) U).natDegree = r*B := by
    simpa using hp.faceCol_degree
      (ho g).2.vertex (by decide) (by decide)
  obtain ⟨b,d,hU,hV⟩ := two_rims hn (Nat.mul_pos hs h.dp) (Q := V) (hm ▸ h₅)
    (fun b => ⟨hm ▸ h₃ b,(h₁ b).2.orders,(h₁ b).1,h₄ b⟩)
  refine ⟨_,_,_,d,ht b,h₂ b,?_,hU,hV⟩
  obtain ⟨t,ht'⟩ := top_exists (dir 1 1) (h₄ b)
  have hx : dir 1 1 0 * ↑(r*D:ℕ) < (↑(r*B:ℕ):ℤ) := by
    rw [dir_zero,one_mul]
    exact_mod_cast Nat.mul_lt_mul_of_pos_left hl hr
  have hh := (h₁ b).1 (by decide) hx (h₃ b) ht'
  unfold Level
  apply ht'.bound.mono
  rw [dir_one,mul_one]
  apply le_of_eq
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (↑(r*D:ℕ):ℤ) ≠ 0)
  push_cast at hh ⊢
  linear_combination hh

theorem lower (h : Data r s D 3 B γ P Q R f J) (hd : D.Coprime 3) (hb : B = 2*D)
    (hz : 0 < f.rootMultiplicity z) (hu : f.rootMultiplicity z < B)
    (hj : 1 ≤ l) (hγ : l ≤ γ) (hp : Level (dir 1 l) P (r*B)) :
    ∃ U V W, Data r s D 3 B γ U V W f J ∧ Level (dir 1 1) U (r*B) := by
  apply lower_of_orders h hb _ hj hγ hp
  intro _ _ _ g
  exact g.outer_orders (by decide) hd (by have := h.dp; omega) hz hu

theorem rims (h : Data r s D 3 B γ P Q R f J) (hd : D.Coprime 3) (hb : B = 2*D)
    (hz : 0 < f.rootMultiplicity z) (hu : f.rootMultiplicity z < B) (hγ : 1 ≤ γ) :
    ∃ U V W d, Data r s D 3 B γ U V W f J ∧ Level (dir 1 1) U (r*B) ∧
      Level (dir 1 1) V (s*B) ∧ Rim (r*D) U d ∧ Rim (s*D) V d := by
  apply rims_of_orders h hb _ hγ
  intro _ _ _ g
  exact g.outer_orders (by decide) hd (by have := h.dp; omega) hz hu

end J2.DoubleRim
