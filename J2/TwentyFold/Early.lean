module

public import J2.TwentyFold.Input

/-! # The only possible first split strictly between exterior widths two and three -/

@[expose] public section
noncomputable section
namespace J2.TwentyFold
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R : Plane K} {f g : K[X]} {z J a u : K} {i j m n : ℕ} {w : Weight}

private theorem spacing {p q d k : ℤ} (hp : 0 < p) (hq : p < q) (hu : q < p*3)
    (hs : 2*q ≠ 3*p) (hk : k = 18 ∨ k = 36) (hd : 0 < d)
    (ho : 54*q-p*54 ∣ (p*3-q)*k) (hm : p ∣ d*q) : 4 ≤ d := by
  have hl := Int.le_of_dvd (mul_pos (sub_pos.mpr hu) (show 0 < k by omega)) ho
  have ht : q < 2*p := by rcases hk with rfl|rfl <;> omega
  obtain ⟨b,hb⟩ := hm
  have h₁ : d < b := lt_of_mul_lt_mul_left (by
    rw [← hb,mul_comm p]; exact mul_lt_mul_of_pos_left hq hd) hp.le
  have h₂ : b < 2*d := lt_of_mul_lt_mul_left (by
    rw [← hb]; linear_combination d*ht) hp.le
  have h₃ : 54*b-d*54 ∣ (d*3-b)*k := by
    apply (mul_dvd_mul_iff_right hp.ne').mp
    convert mul_dvd_mul_left d ho using 1
    · linear_combination -54*hb
    · linear_combination k*hb
  by_contra! ha
  interval_cases d <;> interval_cases b <;> omega

omit [CharZero K] [IsAlgClosed K] in
private theorem gaps {k : ℤ} (hx : 0 < w 0) (hy : w 0 < w 1) (hu : w 1 < w 0*3)
    (hs : 2*w 1 ≠ 3*w 0) (hk : k = 18 ∨ k = 36)
    (ho : 54*w 1-w 0*54 ∣ (w 0*3-w 1)*k) : Gaps 4 (faceCol w (54*w 1) P) := by
  intro i j hi hj hij
  obtain ⟨d,hd,he⟩ := profile_hit (i := 1) hi
  obtain ⟨t,ht,ht'⟩ := profile_hit (i := 1) hj
  have h₁ := (mem_face_iff.mp hd).2
  have h₂ := (mem_face_iff.mp ht).2
  rw [wt_pair,he] at h₁
  rw [wt_pair,ht'] at h₂
  have := spacing hx hy hu hs hk (show 0 < (j:ℤ)-i by omega) ho
    ⟨(d 0:ℤ)-t 0,by linear_combination h₂-h₁⟩
  omega

theorem Side.pure (h : Side P Q f z J) (hx : 0 < w 0) (hy : w 0 < w 1)
    (hs : 2*w 1 ≠ 3*w 0) (hp : Level w P 54) : ∃ a : K, PureRow w P 54 a := by
  have h₀ := h.orders.2
  have hd : w 0*54 < 54*w 1 := by omega
  have ht := top_of_mem hp h₀.vertex (by simp [wt_idx])
  have hf := ht.faceCol_ne hx.ne'
  have he := hp.faceCol_degree h₀.vertex hx (hx.trans hy)
  by_contra hh
  obtain ⟨hu,a,ha,hdiv⟩ := outer_pole h.equation h.jn (by decide : 132+3 = 54+81)
    h₀.vertex (by decide) (by decide) hx (hx.trans hy) hd hp hh
  let g := faceCol w (54*w 1) P
  have hdg : g.natDegree = 54 := he
  have hl (b : K) : g.rootMultiplicity b < 54 := lt_of_le_of_ne
    ((order_le_degree _ b).trans_eq hdg) (fun hb => hh ⟨b,full_multiplicity hf he hb⟩)
  have hm (b : K) : 18 ∣ g.rootMultiplicity b := h₀.orders (hx.trans hy) hx.ne' hd ht b
  have hk : (g.rootMultiplicity a:ℤ) = 18 ∨ (g.rootMultiplicity a:ℤ) = 36 := by
    change 0 < g.rootMultiplicity a at ha
    have := hm a
    have := hl a
    omega
  have hg : Gaps 4 g := gaps hx hy hu hs hk hdiv
  obtain ⟨b,_,hb,hlb⟩ := hg.order_at_zero hf ((hl 0).trans_eq hdg.symm)
  have := Nat.le_of_dvd hb (hm b)
  omega

theorem Input.descend (h : Input P Q f z J) {l : ℕ} (hl : 2 ≤ l) (hu : l ≤ 5)
    (hp : Level (dir 1 l) P 54) :
    ∃ U V, Input U V f z J ∧ Level (dir 1 2) U 54 := by
  induction l,hl using Nat.le_induction generalizing P Q with
  | base => exact ⟨_,_,h,hp⟩
  | succ k hk ih =>
    obtain ⟨a,ha⟩ := h.toSide.pure (by simp) (by simp; omega) (by simp; omega) hp
    obtain ⟨hb,hf⟩ := ha.translate hp (by simp) (n := k+1) (by simp)
    have ok {U : Plane K} {t : ℕ} (ho : Cover.Original 4 1 t U) :
        Cover.Original 4 1 t (subst (x K) (shiftY (k+1) a) U) := by
      by_cases hz : a = 0
      · simpa [hz,shiftY] using ho
      have hne : k+1 ≠ 3 := by
        intro he
        rw [he] at hp ha
        exact hz (h.hp.no_unit rfl (by decide) (by decide) h.orders.2.vertex hp ha)
      exact ho.shift (n := k-3) (by omega) a
    have hs : Input _ _ f z J :=
      ⟨h.toSide.shift (k+1) (by omega) a,ok h.hp,ok h.hq⟩
    refine ih hs (by omega) (advance hb hf (by decide) (by simp) rfl (by simp) ?_)
    intro u t hu' ht hh
    have hv : (2:ℤ) ≤ k := by omega
    apply hs.toSide.pure _ _ _ hh
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]; nlinarith
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]; nlinarith

theorem Side.jump {v : Weight} (h : Side P Q f z J) (hp : Level w P 54) (hf : MonoRow w P 54)
    (hs : ∀ u t : ℤ, 0 < u → 0 < t → let b := blend w v u t
      0 < b 0 ∧ b 0 < b 1 ∧ b 1 < 2*b 0 ∧ 2*b 1 ≠ 3*b 0) :
    Level v P 54 := by
  have hh := (hf.top v).bound
  rw [wt_idx,Nat.cast_zero,zero_mul,zero_add] at hh
  by_contra hn
  obtain ⟨u,t,hu,ht,hb,d,hd,hlt⟩ := hp.next hh hn
  let y := blend w v u t
  obtain ⟨hx,hy,hl,hs'⟩ := hs u t hu ht
  rw [show u*(↑(54:ℕ)*w 1)+t*(↑(54:ℕ)*v 1) = ↑(54:ℕ)*y 1 by simp [y,blend]; ring] at hb hd
  obtain ⟨a,ha⟩ := h.pure hx hy hs' hb
  have hc : PureCorner y P 0 54 a := by simpa [PureCorner,PureRow,wt_idx] using ha
  change 0 < y 0 at hx
  have hv : ¬ y 0 ∣ y 1 := by
    rintro ⟨l,he⟩
    have ht : 1 < l := lt_of_mul_lt_mul_left (by rw [mul_one,← he]; exact hy) hx.le
    have := mul_le_mul_of_nonneg_left (show 2 ≤ l by omega) hx.le
    change y 1 < 2*y 0 at hl
    omega
  have hm : MonoRow y P 54 := by simpa [MonoRow,MonoCorner,wt_idx] using hc.trivial (by decide) hv hx.ne'
  rw [hm.eq hd,
    wt_idx,Nat.cast_zero,zero_mul,zero_add] at hlt
  exact lt_irrefl _ hlt

structure Split (P Q R : Plane K) (f : K[X]) (z J : K) : Prop extends Side P Q f z J where
  table : Residue.Table P Q R 54 81 2
  back : border (invert 2 54 P) = X^54
  origin : Bound (inward 2 1) P (-28)
  levelP : Level (dir 2 3) P 54
  mass : ∃ a : K, 0 < (faceCol (dir 2 3) 162 P).rootMultiplicity a ∧
    (faceCol (dir 2 3) 162 P).rootMultiplicity a < 54

theorem Input.split (h : Input P Q f z J) (hp : Level (dir 1 2) P 54) :
    ∃ U V R, Split U V R f z J := by
  obtain ⟨a,ha⟩ := h.toSide.pure (by decide) (by decide) (by decide) hp
  obtain ⟨hb,hf⟩ := ha.translate hp (n := 2) (by decide) (by decide)
  let U := subst (x K) (shiftY 2 a) P
  let V := subst (x K) (shiftY 2 a) Q
  have s : Side U V f z J := h.toSide.shift 2 (by decide) a
  have ht := top_of_mem hb s.orders.2.vertex (by simp [wt_idx])
  have hq : Level (dir 1 2) V 81 := by
    obtain ⟨d,hd⟩ := top_exists (dir 1 2) s.qn
    have hh := s.orders.1 (by decide) (by decide) ht hd
    norm_num at hh
    exact hd.bound.mono (by norm_num; omega)
  have hm : MonicY U 54 := by
    refine ⟨hb.axis_of_level (by decide),?_⟩
    rw [hb.slice_corner,s.first,show 54 = (f^2).natDegree by rw [natDegree_pow,h.degree],
      coeff_natDegree,(h.monic.pow 2).leadingCoeff,map_one]
  obtain ⟨R,t⟩ := table hm (by decide) (by decide : 0 < 2) hb hq
  have hh : Level (dir 2 3) U 54 := s.jump hb hf (by
    intro u t hu ht; simp only [blend,dir_zero,dir_one]; omega)
  have ho : Bound (inward 2 1) P (-28) := by
    intro d hd
    have h' := h.hp.bound _ hd
    rw [wt_inward] at h' ⊢
    omega
  refine ⟨U,V,R,s,t,?_,ho.subst (bound_x _ _) (bound_shiftY (by decide) _),hh,?_⟩
  · have hg := (hm.invert hb).border_monic
    obtain ⟨b,hb',he⟩ := hf
    have ht' : border (invert 2 54 U) = C b*X^54 := by
      refine (hb.border_reindex 1).trans ?_
      change col (face _ _ _) = _
      rw [he]; simp
    change (border (invert 2 54 U)).Monic at hg
    rw [ht'] at hg ⊢
    have hc := hg.leadingCoeff
    rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one] at hc
    rw [hc,map_one,one_mul]
  have hn := (top_of_mem hh s.orders.2.vertex (by simp [wt_idx])).faceCol_ne (by decide)
  have he := hh.faceCol_degree s.orders.2.vertex (by decide) (by decide)
  obtain ⟨b,hb'⟩ := IsAlgClosed.exists_root _ (by
    rw [Polynomial.degree_eq_natDegree hn,he]; decide)
  refine ⟨b,(rootMultiplicity_pos hn).mpr hb',?_⟩
  apply lt_of_le_of_ne ((order_le_degree _ b).trans_eq he)
  intro ho
  have hpc : PureCorner (dir 2 3) U 0 54 b := by
    simpa [PureCorner,wt_idx] using full_multiplicity hn he ho
  have hm' : MonoRow (dir 2 3) U 54 := by
    simpa [MonoCorner,MonoRow,wt_idx] using hpc.trivial (by decide) (by decide) (by decide)
  exact h.whole (s.jump hh hm' (by
    intro u t hu ht; simp only [blend,dir_zero,dir_one]; omega))

end J2.TwentyFold
