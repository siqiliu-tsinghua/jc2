module

public import J2.ThreeEightyNine.EightOutside
public import J2.Octuple.Next
public import J2.Poles.OuterFacePole
public import J2.Poles.NextDiagonal

/-! # Equality of the multiplicity bound conflicts with the next pole -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Octuple

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J z : K} {f : K[X]} {p n q k l i : ℕ} {T : ℕ → Plane K}

private theorem full {r : ℕ} (hp : 0 < p) (hu : p ≤ 5) (he : k+6*p = 66)
    (hr : 0 < r) (hd : 6 ∣ r) (hl : (p+1)*r ≤ k)
    (hq : 1 ≤ q) (hq' : q ≤ 4) (hs : k ∣ q*r) : k = (p+1)*r := by
  rw [show k = 66-6*p by omega] at hs
  interval_cases p <;> interval_cases q <;> norm_num at hs hl ⊢ <;> omega

private theorem no_pole {r : ℕ} {v : Weight} {L : ℤ}
    (hp : 0 < p) (hy : 0 < v 1) (hr : 0 < r)
    (hl : L = v 0*6+v 1*k) (hv : v 0 = (↑p+1)*v 1)
    (he : k = (p+1)*r) (hdiv : L-v 0*6 ∣ (v 0*2-v 1)*r) : False := by
  have hh : ((p:ℤ)+1)*(v 1*r) ∣ (2*(p+1)-1)*(v 1*r) := by
    rw [hl,hv,he] at hdiv
    push_cast at hdiv
    convert hdiv using 1 <;> ring
  have h' := (mul_dvd_mul_iff_right (mul_pos hy (Int.natCast_pos.mpr hr)).ne').mp hh
  have : (p:ℤ)+1 ∣ 1 := by
    simpa using dvd_sub (dvd_mul_left ((p:ℤ)+1) 2) h'
  exact absurd (Int.le_of_dvd (by decide) this) (by omega)

theorem Split.terminal (s : Split P p 1) (h : Board P Q R f J) (hT : Rows P Q T)
    (hd : Lead T q) (hq : 1 ≤ q) (hq' : q ≤ 4) (hpq : q ≤ 3 ∨ p ≤ 3) :
    Bound (axis 0) P 6 := by
  by_contra hn
  have hp := s.pos
  have hp' := s.limit
  have o := h.orders.2
  let k := 66-6*p
  have he : k+6*p = 66 := by omega
  have hz : (faceCol (dir p 1) 66 P).rootMultiplicity 0 = k := by
    have hr := s.order
    rw [mul_one] at hr
    exact Nat.eq_sub_of_add_eq hr
  have ht₀ : Top (dir p 1) P 66 := top_of_mem
    (by simpa [Level] using s.level) o.vertex (by simp [wt_idx])
  obtain ⟨v,L,hy,hx,hl,ht,hdeg,ho⟩ :=
    next_from_integral (m := 66) hp ht₀ hz (l := 6) (by omega) hn
  have hv : 0 < v 0 := (mul_pos (Int.natCast_pos.mpr hp) hy).trans hx
  have hL : v 0*(6:ℤ) < L := by
    rw [hl]
    exact lt_add_of_pos_right _ (mul_pos hy (by omega))
  have hf := ht.faceCol_ne hv.ne'
  have hg : Gaps (p+1) (faceCol v L P) := Poles.separated hy hx
  obtain ⟨x,hx',hr,hr'⟩ := hg.order_at_zero hf (by omega)
  have hdv := o.orders hy hv.ne' hL ht x
  have hlim : p ≤ 5 := by
    have := Nat.mul_le_mul_left (p+1) (Nat.le_of_dvd hr hdv)
    omega
  have hs := s.shares h hT hd hq hq' (by omega)
  have all (z : K) (hz : z ≠ 0) (hpos : 0 < (faceCol v L P).rootMultiplicity z) :
      k = (p+1)*(faceCol v L P).rootMultiplicity z :=
    full hp hlim he hpos (o.orders hy hv.ne' hL ht z) ((hg.order_bound hz).trans_eq hdeg)
      hq hq' (hs.next hp s.level (l := 6) (by omega) hy hx hl ht z)
  have hfull := all x hx' hr
  have hzero : (faceCol v L P).rootMultiplicity 0 = 0 := by
    have := hg.mass hf hx'
    omega
  have hv' : v 0 = (↑p+1)*v 1 := by
    by_contra hh
    have hg' : Gaps (p+2) (faceCol v L P) := by
      rcases lt_or_gt_of_ne hh with hh|hh
      · exact between hy hx hh hp
      exact separated (p := p+1) hy (by push_cast; exact hh)
    have := hg'.order_bound hx'
    rw [show p+2 = p+1+1 by omega,add_mul,one_mul] at this
    omega
  obtain ⟨z,hz,hdiv⟩ := outer_face_pole (c := 2) h.equation h.jn rfl hv
    (by norm_num; have := le_mul_of_one_le_left hy.le (show 1 ≤ (p:ℤ) by omega); omega)
    hL ht (by omega) (by
      intro z heq
      by_cases hz : z = 0
      · subst z; omega
      have := hg.order_bound hz
      have := Nat.mul_le_mul_right ((faceCol v L P).rootMultiplicity z)
        (show 2 ≤ p+1 by omega)
      omega)
  have hz' : z ≠ 0 := by intro hh; subst z; omega
  exact no_pole hp hy hz hl hv' (all z hz' hz) hdiv

theorem Board.rectangle (h : Board P Q R f J)
    (lead : ∀ {U V D : Plane K} {M : ℕ → Plane K},
      Board U V D f J → Rows U V M → ∃ q, 1 ≤ q ∧ q ≤ 2 ∧ Lead M q) :
    ∃ U V D, Board U V D f J ∧ Bound (axis 0) U 6 ∧ Bound (axis 0) V 9 := by
  obtain ⟨U,V,D,g,hs⟩ := h.normalize
  obtain ⟨guide,o⟩ := g.orders
  have hu : Bound (axis 0) U 6 := by
    rcases hs with h₁₀|⟨p,n,s⟩
    · exact o.cap (k := 10) (by decide) rfl h₁₀
    have ht : Residue.Table U V D 66 99 4 := g.table
    choose M hM using MomentOrder.moment_table ht (by decide) (by decide)
    obtain ⟨q,hq,hq',hd⟩ := lead g hM
    obtain rfl := s.single g hM hd hq hq'
    exact s.terminal g hM hd hq (by omega) (by omega)
  exact ⟨U,V,D,g,hu,guide.right (by decide) (by decide) o.vertex (by decide) hu
    g.table.monic.bound⟩

end J2.ThreeEightyNine.Eights
