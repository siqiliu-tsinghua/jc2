module

public import J2.DoubleSeven.Moments
public import J2.Poles.DoubleHeight

/-! # The exterior clock forces a single centre above the diagonal -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}
variable {W : Weight}

namespace Twin

theorem guides (h : Twin P Q R f J) :
    Guides P 8 Q 12 12 ∧ OuterOrders P 40 8 := by
  have hu := h.leftRoot
  exact h.outer_orders (z := 0) (by decide) (by decide) (by decide) (by omega) (by omega)

theorem above (h : Twin P Q R f J) (hx : 0 < W 0) (hy : W 0 < W 1)
    (hp : Level W P 40) : ∃ z : K, PureRow W P 40 z := by
  have ho := h.guides.2
  have ht := top_of_mem hp ho.vertex (by simp [wt_idx])
  have hn := ht.faceCol_ne hx.ne'
  have hd := hp.faceCol_degree ho.vertex hx (hx.trans hy)
  have hu : W 0*(↑(8:ℕ):ℤ) < ↑(40:ℕ)*W 1 := by omega
  by_contra hh
  obtain ⟨hl,t,hm,hdiv⟩ := outer_pole (c := 3) h.equation h.jn rfl ho.vertex
    (by decide) (by decide) hx (hx.trans hy) hu hp hh
  let D := faceCol W (↑(40:ℕ)*W 1) P
  have hv : D.rootMultiplicity t < 40 := lt_of_le_of_ne ((order_le_degree _ _).trans_eq hd)
    (fun he => hh ⟨_,full_multiplicity hn hd he⟩)
  have ho' : 8 ∣ D.rootMultiplicity t := ho.orders (hx.trans hy) hx.ne' hu ht _
  have hl' : (0:ℤ) < W 0*3-W 1 := by omega
  change 0 < D.rootMultiplicity t at hm
  have hw := Int.le_of_dvd (mul_pos (sub_pos.mpr hl) (Int.natCast_pos.mpr hm)) hdiv
  change (↑(40:ℕ):ℤ)*W 1-W 0*↑(8:ℕ) ≤ (W 0*↑(3:ℕ)-W 1)*D.rootMultiplicity t at hw
  have h24 : 24 ≤ D.rootMultiplicity t := by
    by_contra! hlt
    have hh' := mul_le_mul_of_nonneg_left (show (D.rootMultiplicity t:ℤ) ≤ 16 from by omega)
      hl'.le
    norm_num at hw
    omega
  have h3 : 2*W 1 < 3*W 0 := by
    have hh' := mul_le_mul_of_nonneg_left (show (D.rootMultiplicity t:ℤ) ≤ 32 from by omega)
      hl'.le
    norm_num at hw
    omega
  have hg : Gaps 3 D := no_half_gap (by
    rintro ⟨u,he⟩
    have : 2 < u := lt_of_mul_lt_mul_left (by omega) hx.le
    have : u < 3 := lt_of_mul_lt_mul_left (by omega) hx.le
    omega)
  have hz : t = 0 := by
    by_contra hz
    have hv' := hg.order_bound hz
    rw [hd] at hv'
    omega
  subst t
  obtain ⟨t,_,hp',hr⟩ := hg.order_at_zero hn (hv.trans_eq hd.symm)
  have hv' := Nat.le_of_dvd hp' (ho.orders (hx.trans hy) hx.ne' hu ht t)
  rw [hd] at hr
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem slide (h : Twin P Q R f J) (hl : 0 < l) (hu : l ≤ 5) (z : K) :
    Twin (subst (x K) (shiftY l z) P) (subst (x K) (shiftY l z) Q)
      (subst (x K) (shiftY l z) R) f J :=
  ⟨h.shear hl hu z,h.leftRoot,h.rightRoot,h.simple⟩

theorem diagonal (h : Twin P Q R f J) :
    ∃ U V W, Twin U V W f J ∧ Level (dir 1 1) U 40 ∧ Level (dir 1 1) V 60 := by
  suffices ∀ l : ℕ, 1 ≤ l → l ≤ 5 → Level (dir 1 l) P 40 →
      ∃ U V W, Twin U V W f J ∧ Level (dir 1 1) U 40 ∧ Level (dir 1 1) V 60 from
    this 5 (by decide) le_rfl h.table.first
  intro l hl hu hp
  induction l,hl using Nat.le_induction generalizing P Q R with
  | base =>
    have hv : Level (dir 1 1) P 40 := by simpa using hp
    refine ⟨_,_,_,h,hv,?_⟩
    obtain ⟨g,o⟩ := h.guides
    obtain ⟨n,ht⟩ := top_exists (dir 1 1) (show Q ≠ 0 from
      fun hq => (pow_ne_zero 3 h.monic.ne_zero) (by rw [← h.second,hq,map_zero]))
    have hh := g (by decide) (by decide)
      (top_of_mem hv o.vertex (by simp [wt_idx])) ht
    exact ht.bound.mono (by norm_num at hh ⊢; omega)
  | succ r hr ih =>
    obtain ⟨z,hz⟩ := h.above (by simp) (by rw [dir_zero,dir_one]; omega) hp
    obtain ⟨hb,hf⟩ := hz.translate hp (by simp) (n := r+1) (by simp)
    have g := h.slide (by omega) hu z
    refine ih g (by omega) (advance hb hf (by decide) (by simp) rfl (by simp) ?_)
    intro u t ha hb hc
    apply g.above _ _ hc
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      nlinarith

end Twin

end J2.DoubleSeven
